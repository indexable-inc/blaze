//! A finite model of primitive typed expressions. Never invoke user code during
//! search. A missing operation, a panic or exhausted fuel leaves a hole in the
//! domain, so an otherwise exhaustive traversal cannot discharge the clause.
const std = @import("std");
const h = @import("../body/hir.zig");
const Typed = @import("../body/typed.zig").Typed;
const ty = @import("../types/ty.zig");
const numbers = @import("../types/numbers.zig");
const primRange = @import("range/prove.zig").primRange;
const A = std.mem.Allocator;
const ArrayList = std.ArrayList;
const Int = i130;
const budget = 256;
const terms = @import("range/terms.zig");
const stored = @import("../body/stored.zig");

const laws = @import("../../base/laws.zig");
const data = @import("../body/contracts.zig");
pub const Finding = data.Finding;
const Bound = data.Bound;
const Worker = @import("../items/mod.zig").CrateDatabase.Worker;
const portable = @import("../types/portable.zig");
const query = @import("../types/query.zig");

/// Positions in the actual operand list, never local ids from the called body.
pub const Slot = struct { input: ?u32, slice: u32 };

pub const Answer = struct {
    slots: []const Slot = &.{},
    findings: []const Finding = &.{},
    bounds: []const Bound = &.{},

    pub fn write(self: Answer, w: *portable.Writer, scratch: A, item: u32) !void {
        var bytes = w.bytes(scratch);
        try bytes.one(Answer, &self);
        try w.row(item, .contracts, &.{bytes.bytes.items});
    }

    pub fn read(r: *portable.Record, a: A, item: u32) portable.Record.Error!?Answer {
        const row = r.find(item, .contracts) orelse return null;
        return try r.one(a, Answer, row.front);
    }

    pub fn proved(self: Answer, index: usize) bool {
        for (self.findings) |f| if (f.index == index) return (f.evidence() orelse return false).permitsRewrite();
        return false;
    }
};

pub fn ask(q: *Worker, d: Def) query.Error!*const Answer {
    const result = try @import("../types/cache.zig").ask(q, d, .contracts, compute);
    return @ptrCast(@alignCast(result.body));
}

/// What a proof says of the result of `d`, whose body is the one that runs. The answer rests on that body.
pub fn promised(q: *Worker, d: Def) query.Error![]const Bound {
    if (d.isMade()) return &.{};
    switch (q.kind(d)) {
        .fn_ => {},
        // A method of a trait may be another one at the call.
        .assoc_fn => if (q.kind(q.parent(d) orelse return &.{}) != .impl) return &.{},
        else => return &.{},
    }
    const clauses = &q.db.crates.inReuseKey()[d.crate].builtins.attributes.contracts;
    if (clauses.count() == 0) return &.{};
    for (q.attrs(d)) |at| {
        const clause = clauses.get(at) orelse continue;
        if (clause.native and clause.ensures) break;
    } else return &.{};
    q.read(d, .body);
    return (try ask(q, d)).bounds;
}

fn compute(q: *Worker, d: Def) query.Error!query.Stored {
    const out = try q.a.create(Answer);
    out.* = .{};
    const checked = try stored.checked(q, d);
    if (checked.* != .body or !checked.body.has_contracts)
        return .{ .kind = .contracts, .body = out, .final = checked.* == .body };
    if (q.reads == null) {
        if (q.db.recordOf(d, .contracts)) |record| {
            if (try record.miss(?Answer, Answer.read(record, q.a, d.index))) |found| {
                out.* = found;
                checked.body.leave(q.db, .contracts);
                return .{ .kind = .contracts, .body = out, .final = true, .mapped = true };
            }
        }
    }
    const scope = try stored.Stay.begin(q, d);
    defer scope.end(q);
    const scratch = scope.room.arena.allocator();
    const body = checked.body.open(scratch, .contracts) catch |err| {
        if (err == error.OutOfMemory) return error.OutOfMemory;
        return q.failed(d, err);
    };
    const cycles = q.cycles;
    out.findings = try searchFor(
        q.a,
        scratch,
        scope.ts,
        q,
        &body.h,
        &body.t,
        q.text(q.name(d)),
        null,
        try walked(q, scratch, scope.ts, &body),
    );
    out.bounds = try bounds(q.a, scratch, scope.ts, q.lang(.slice_len_fn), &body.h, &body.t, out.*);
    out.slots = try slotContracts(q, scope.ts, &body.h, &body.t);
    const final = cycles == q.cycles;
    if (final) checked.body.leave(q.db, .contracts);
    return .{ .kind = .contracts, .body = out, .final = final };
}

/// The conditions that the proof of the subscripts settles, by index. A body that it cannot follow settles none.
fn walked(q: *Worker, a: A, ts: ty.Types, body: *const stored.Checked.Body) query.Error![]const bool {
    const out = try a.alloc(bool, body.h.contracts.len);
    @memset(out, false);
    for (body.h.contracts) |c| {
        if (c.native and c.ensures) break;
    } else return out;
    const flow = @import("mod.zig");
    const d = body.h.owner;
    const mark = q.mark();
    const output = @import("stored.zig").declared(ts, q, d) catch |err|
        return if (err == error.OutOfMemory) error.OutOfMemory else out;
    const list = flow.clauses(
        a,
        ts,
        q,
        &body.h,
        &body.t,
        output,
        q.db.crates.inReuseKey()[d.crate].options.edition,
    ) catch |err| {
        if (err == error.OutOfMemory) return error.OutOfMemory;
        // Whoever asks for the graph meets the same and reports it.
        q.forget(mark);
        return out;
    };
    // Without the condition itself among them nothing was walked, as in an edition of Rust.
    for (body.h.contracts, out, 0..) |c, *settled, i| {
        var walk = false;
        settled.* = c.native and c.ensures and for (list) |part| {
            if (part.index != i) continue;
            if (!part.proved) break false;
            walk = walk or part.no != null;
        } else walk;
    }
    return out;
}

fn sliceParam(
    ts: ty.Types,
    b: *const h.Body,
    t: *const Typed,
    limit: h.Expr,
    measure: Def,
    loan: enum { shared, any },
) ?u32 {
    const i = @backingInt(limit);
    const call = b.exprs[i];
    if (call != .method or t.resolution[i] != .item or t.resolution[i].item.def != measure) return null;
    if (t.expr_ty[i] != ty.Term.usize or t.adjust_at[i] != t.adjust_at[i + 1]) return null;
    const r = @backingInt(call.method.receiver);
    for (t.adjusts[t.adjust_at[r]..t.adjust_at[r + 1]]) |step| {
        if (step.kind == .deref and step.kind.deref == null) continue;
        if (step.kind == .borrow and step.kind.borrow.mutability == .not) continue;
        return null;
    }
    var receiver = b.exprs[r];
    if (receiver == .unary and receiver.unary.op == .deref and t.resolution[r] == .builtin)
        receiver = b.exprs[@backingInt(receiver.unary.value)];
    if (receiver != .local) return null;
    for (b.params, 0..) |pat, j| {
        const p = b.pats[@backingInt(pat)];
        if (p != .bind or
            p.bind.local != receiver.local or
            p.bind.mode.is_mut or
            p.bind.mode.by_ref or
            p.bind.sub != .none)
        {
            continue;
        }
        const k = ts.get(t.pat_ty[@backingInt(pat)]);
        if (k != .ref or (loan == .shared and k.ref.mutability != .not) or ts.tag(k.ref.ty) != .slice) return null;
        return @intCast(j);
    }
    return null;
}

fn slotContracts(q: *Worker, ts: ty.Types, b: *const h.Body, t: *const Typed) A.Error![]const Slot {
    const measure = q.lang(.slice_len_fn) orelse return &.{};
    var list: ArrayList(Slot) = .empty;
    for (b.input_bounds) |condition| {
        const slice = sliceParam(ts, b, t, condition.limit, measure, .shared) orelse continue;
        for (b.params, 0..) |pat, i| {
            if (pat != condition.pat or t.pat_ty[@backingInt(pat)] != ty.Term.usize) continue;
            try list.append(q.a, .{ .input = @intCast(i), .slice = slice });
            break;
        }
    }
    if (b.output_limit.unwrap()) |limit| {
        if (sliceParam(ts, b, t, limit, measure, .shared)) |slice|
            try list.append(q.a, .{ .input = null, .slice = slice });
    }
    return list.items;
}

/// What each condition that is proved says of the result, one entry for each part joined by `&&`.
fn bounds(
    a: A,
    scratch: A,
    ts: ty.Types,
    measure: ?Def,
    b: *const h.Body,
    t: *const Typed,
    answer: Answer,
) A.Error![]const Bound {
    var list: ArrayList(Bound) = .empty;
    var parts: ArrayList(h.Expr) = .empty;
    for (b.contracts, 0..) |c, i_clause| {
        // A caller has the value only on one side of a `match`, which these facts do not say yet.
        if (!c.native or !c.ensures or c.success or !answer.proved(i_clause)) continue;
        const closure = b.exprs[@backingInt(c.condition)].closure;
        const pat = b.pats[@backingInt(closure.params[0].pat)];
        if (pat != .bind or pat.bind.sub != .none) continue;
        try parts.append(scratch, closure.body);
        while (parts.pop()) |part| {
            const i = @backingInt(part);
            const expr = b.exprs[i];
            if (expr != .binary or t.resolution[i] != .builtin) continue;
            if (expr.binary.op == .and_) {
                try parts.appendSlice(scratch, &.{ expr.binary.rhs, expr.binary.lhs });
                continue;
            }
            const straight = returns(b, t, expr.binary.lhs, pat.bind.local);
            if (!straight and !returns(b, t, expr.binary.rhs, pat.bind.local)) continue;
            const op: h.Op = switch (expr.binary.op) {
                .eq => .eq,
                .lt => if (straight) .lt else .gt,
                .le => if (straight) .le else .ge,
                .gt => if (straight) .gt else .lt,
                .ge => if (straight) .ge else .le,
                else => continue,
            };
            const other = if (straight) expr.binary.rhs else expr.binary.lhs;
            const r = @backingInt(other);
            if (t.expr_ty[@backingInt(expr.binary.lhs)] != t.expr_ty[@backingInt(expr.binary.rhs)]) continue;
            const rhs = b.exprs[r];
            if (rhs == .lit and rhs.lit == .int and !rhs.lit.int.negated and t.resolution[r] == .builtin) {
                // One that wraps is another number.
                if ((Domain.of(t.expr_ty[r], ts.word()) orelse continue).fit(rhs.lit.int.value) == null) continue;
                try list.append(a, .{ .op = op, .number = rhs.lit.int.value });
            } else if (rhs == .local and
                Domain.of(t.expr_ty[r], ts.word()) != null and
                t.adjust_at[r] == t.adjust_at[r + 1])
            {
                for (b.params, 0..) |id, position| {
                    const p = b.pats[@backingInt(id)];
                    if (p != .bind or p.bind.local != rhs.local or p.bind.mode.is_mut or p.bind.mode.by_ref) continue;
                    try list.append(a, .{ .op = op, .input = @intCast(position) });
                    break;
                }
            } else if (measure) |len| {
                // A call cannot change the length of a slice that is lent to it.
                const slice = sliceParam(ts, b, t, other, len, .any) orelse continue;
                try list.append(a, .{ .op = op, .input = slice, .length = true });
            }
        }
    }
    return list.items;
}

/// Whether `e` reads the returned value through its parameter.
fn returns(b: *const h.Body, t: *const Typed, e: h.Expr, result: h.Local) bool {
    const i = @backingInt(e);
    const node = b.exprs[i];
    if (node != .unary or node.unary.op != .deref or t.resolution[i] != .builtin) return false;
    const base = b.exprs[@backingInt(node.unary.value)];
    return base == .local and base.local == result;
}

/// What an `ensures` asks and the name that it has for the result.
const Question = struct {
    condition: h.Expr,
    result: ?h.Local,

    fn of(b: *const h.Body, clause: h.Body.Contract) ?Question {
        const closure = b.exprs[@backingInt(clause.condition)].closure;
        if (!clause.success) {
            const pat = b.pats[@backingInt(closure.params[0].pat)];
            if (pat != .bind and pat != .wild) return null;
            return .{ .condition = closure.body, .result = if (pat == .bind) pat.bind.local else null };
        }
        const arm = b.list(b.exprs[@backingInt(closure.body)].match.arms)[0];
        const inner = b.list(b.pats[@backingInt(arm.pat)].tuple_struct.elems)[0];
        return .{ .condition = arm.body, .result = b.pats[@backingInt(inner)].bind.local };
    }
};

/// Every small slice with the first values of each kind, which are its edges. Where there is no slice, nothing: scalars
/// alone are enumerated or sampled.
const Grid = struct {
    /// How many values each scalar and element takes.
    side: usize = 0,
    count: usize = 0,

    const most = 1024;

    fn of(args: []const Input) Grid {
        for (args) |p| {
            if (p.part == .length) break;
        } else return .{};
        var side: usize = 7;
        while (side > 1) : (side -= 1) {
            var count: usize = 1;
            for (args) |p| count = @min(most + 1, count * @min(side, p.len));
            if (count <= most) return .{ .side = side, .count = count };
        }
        return .{};
    }

    /// False for a round that differs from another only behind the end of a slice.
    fn set(g: Grid, args: []Input, round: usize) bool {
        var index = round;
        var len: Int = 0;
        for (args) |*p| {
            const n = @min(g.side, p.len);
            const digit = index % n;
            index /= n;
            p.value = p.values[digit];
            if (p.part == .length) len = p.value;
            if (p.part == .element and p.field.? >= len and digit != 0) return false;
        }
        return true;
    }
};

/// The value inside the success that lowering puts around an exit of a function that returns `T ! E`.
fn success(b: *const h.Body, e: h.Expr) ?h.Expr {
    const node = b.exprs[@backingInt(e)];
    if (node != .call or !h.wraps(b.exprs, node.call.callee)) return null;
    return b.list(node.call.args)[0];
}

const Domain = struct {
    lo: Int,
    hi: Int,
    boolean: bool,

    fn of(t: ty.Term, word: u8) ?Domain {
        const p = ty.primOf(t) orelse return null;
        if (p == .char) return null;
        const r = primRange(p, word) orelse return null;
        return .{ .lo = r.lo, .hi = r.hi, .boolean = p == .bool };
    }

    fn fit(d: Domain, x: Int) ?Int {
        return if (x >= d.lo and x <= d.hi) x else null;
    }
};

const Input = struct {
    local: h.Local,
    field: ?usize = null,
    prefix: []const u8 = "",
    suffix: []const u8 = "",
    label: []const u8 = "",
    domain: Domain,
    values: [budget]Int = undefined,
    len: usize = 0,
    value: Int = 0,
    /// A slice is its length and then `longest` elements, of which the first `length` count.
    part: enum { whole, length, element } = .whole,

    /// Enough for every way that a search leaves: nothing there, found, passed over, and an order between two.
    const longest = 2;

    fn add(p: *Input, v: Int) void {
        if (p.len == budget or p.domain.fit(v) == null or std.mem.indexOfScalar(Int, p.values[0..p.len], v) != null) {
            return;
        }
        p.values[p.len] = v;
        p.len += 1;
    }

    fn generate(p: *Input, body: *const h.Body) void {
        const d = p.domain;
        for ([_]Int{ 0, 1, -1, 2, -2, d.lo, d.hi, d.lo + 1, d.hi - 1 }) |v| p.add(v);
        for (body.exprs) |n| {
            if (p.len == budget) break;
            if (n != .lit or n.lit != .int) continue;
            const v = numbers.written(n.lit.int.value, n.lit.int.negated);
            p.add(v);
            p.add(v - 1);
            p.add(v + 1);
        }
        var i: Int = 3;
        while (p.len < budget and i <= d.hi) : (i += 1) {
            p.add(i);
            p.add(-i);
        }
    }
};

/// The local whose value `e` is. The name of a lent parameter stands for what its reference leads to: lowering wrote
/// that as a dereference. The reference is shared, and the generator admits only values that nothing can change there.
fn valueOf(b: *const h.Body, t: *const Typed, e: h.Expr) ?h.Local {
    const node = b.exprs[@backingInt(e)];
    if (node == .local) return if (b.locals[@backingInt(node.local)].through) null else node.local;
    if (node != .unary or node.unary.op != .deref) return null;
    const i = @backingInt(node.unary.value);
    const base = b.exprs[i];
    if (base != .local or !b.locals[@backingInt(base.local)].through or t.adjust_at[i] != t.adjust_at[i + 1]) {
        return null;
    }
    return base.local;
}

/// Which `before(..)` left its value in `local`. The proof here follows no assignment, so it reads the expression where
/// it stands.
fn entered(b: *const h.Body, local: h.Local) ?usize {
    for (b.befores, 0..) |entry, i| if (entry.local == local) return i;
    return null;
}

/// The type of the value that a parameter names. Null for one that its function may change.
fn parameterType(ts: ty.Types, b: *const h.Body, local: h.Local, written: ty.Term) ?ty.Term {
    if (!b.locals[@backingInt(local)].through) return written;
    const k = ts.get(written);
    return if (k == .ref and k.ref.mutability == .not) k.ref.ty else null;
}

/// A direct record result with each field supplied explicitly. Keep source
/// order for evaluation. The constructor need not use declaration order.
const Record = struct {
    const limit = 8;
    fields: []const h.FieldInit = &.{},
    result_type: ty.Term = ty.Term.never,

    fn result(q: anytype, m: *const Model, clause: h.Body.Contract) !Record {
        const b = m.b;
        if (clause.law) return .{};
        var e = if (clause.success) success(b, b.value) orelse return .{} else b.value;
        for (0..64) |_| {
            const i = @backingInt(e);
            if (m.t.adjust_at[i] != m.t.adjust_at[i + 1]) return .{};
            switch (b.exprs[i]) {
                .block => |x| {
                    if (x.stmts.len != 0) return .{};
                    e = x.tail.unwrap() orelse return .{};
                },
                .struct_ => |x| {
                    if (x.base == .value or x.fields.len == 0 or x.fields.len > limit) return .{};
                    const v = m.t.expr_ty[i];
                    const k = m.ts.get(v);
                    if (k != .adt) return .{};
                    const info = try q.adt(k.adt.def);
                    if (info.kind != .struct_ or info.flags.unsafe_fields) return .{};
                    // Named calls allow defaults even when no field was omitted.
                    if (info.variants[0].fields.len != x.fields.len) return .{};
                    return .{ .fields = b.list(x.fields), .result_type = v };
                },
                else => return .{},
            }
        }
        return .{};
    }

    fn projection(r: Record, m: *const Model, i: usize, binding: ?h.Local) ?usize {
        if (r.fields.len == 0 or m.t.resolution[i] != .field or m.b.exprs[i] != .field) return null;
        const field = m.b.exprs[i].field;
        const base = @backingInt(field.value);
        if (m.t.expr_ty[base] != r.result_type or m.t.adjust_at[base] != m.t.adjust_at[base + 1]) return null;
        if (!returns(m.b, m.t, field.value, binding orelse return null)) return null;
        for (r.fields, 0..) |init, j| if (init.name == field.name) return j;
        return null;
    }
};

const Model = struct {
    ts: ty.Types,
    b: *const h.Body,
    t: *const Typed,
    args: []Input,
    result: ?h.Local = null,
    out: Int = 0,
    record: Record = .{},
    fields: [Record.limit]Int = undefined,
    fuel: usize = 0,
    bindings: [32]struct { local: h.Local, value: Int } = undefined,
    bound: usize = 0,
    edges: []u2 = &.{},
    novel: bool = false,
    calls: []const ?*const stored.Checked.Body = &.{},
    /// The function that gives the length of a slice.
    measure: ?Def = null,
    /// Whether the condition is about the value of a function that can fail, so that an error leaves with `none`.
    fails: bool = false,
    /// What `return` gave. Its evaluation ends that of everything around it with null, as `jump` does up to its loop.
    left: ?union(enum) { value: Int, none } = null,
    jump: ?struct { loop: h.Expr, again: bool } = null,
    /// What each `before(..)` was on entry, or null where that is not known.
    entries: [8]?Int = @splat(null),

    fn invoke(m: *Model, i: usize, depth: usize) ?Int {
        if (m.calls.len == 0) return null;
        const body = m.calls[i] orelse return null;
        const actual = m.b.list(m.b.exprs[i].call.args);
        if (actual.len != body.h.params.len or actual.len > 8) return null;
        var child: Model = .{ .ts = m.ts, .b = &body.h, .t = &body.t, .args = &.{} };
        for (body.h.params, actual) |id, e| {
            const pat = body.h.pats[@backingInt(id)];
            if (pat != .bind or pat.bind.sub != .none) return null;
            const local = pat.bind.local;
            const formal = parameterType(m.ts, &body.h, local, body.t.pat_ty[@backingInt(id)]) orelse return null;
            if (formal != m.t.expr_ty[@backingInt(e)]) return null;
            if (body.h.locals[@backingInt(local)].through != m.lends(e)) return null;
            child.bindings[child.bound] = .{ .local = local, .value = m.value(e, depth - 1) orelse return null };
            child.bound += 1;
        }
        child.fuel = m.fuel;
        defer m.fuel = child.fuel;
        return child.eval(body.h.value, depth - 1) orelse switch (child.left orelse return null) {
            .value => |v| v,
            .none => null,
        };
    }

    /// Whether the call takes a shared reference to `e`, and changes nothing else about it.
    fn lends(m: *const Model, e: h.Expr) bool {
        const i = @backingInt(e);
        const steps = m.t.adjusts[m.t.adjust_at[i]..m.t.adjust_at[i + 1]];
        return steps.len == 1 and steps[0].kind == .borrow and steps[0].kind.borrow.mutability == .not;
    }

    fn known(m: *const Model, local: h.Local) ?Int {
        for (m.bindings[0..m.bound]) |binding| if (binding.local == local) return binding.value;
        for (m.args) |*p| if (p.local == local and p.field == null) return p.value;
        return if (m.result == local) m.out else null;
    }

    fn edge(m: *Model, i: usize, taken: bool) void {
        if (m.edges.len == 0) return;
        const bit: u2 = if (taken) 2 else 1;
        m.novel = m.novel or m.edges[i] & bit == 0;
        m.edges[i] |= bit;
    }

    fn bind(m: *Model, local: h.Local, v: Int) bool {
        if (m.bound == m.bindings.len) return false;
        m.bindings[m.bound] = .{ .local = local, .value = v };
        m.bound += 1;
        return true;
    }

    /// The slice parameter whose elements `e` leads to.
    fn slice(m: *const Model, e: h.Expr) ?h.Local {
        const i = @backingInt(e);
        for (m.t.adjusts[m.t.adjust_at[i]..m.t.adjust_at[i + 1]]) |step| {
            if (step.kind == .deref and step.kind.deref == null) continue;
            if (step.kind == .borrow and step.kind.borrow.mutability == .not) continue;
            return null;
        }
        const node = m.b.exprs[i];
        const local = if (node == .unary and node.unary.op == .deref)
            m.b.exprs[@backingInt(node.unary.value)]
        else
            node;
        if (local != .local) return null;
        for (m.args) |*p| if (p.local == local.local and p.part == .length) return local.local;
        return null;
    }

    fn length(m: *const Model, local: h.Local) Int {
        for (m.args) |*p| if (p.local == local and p.part == .length) return p.value;
        unreachable;
    }

    /// Null outside the slice, where the program stops.
    fn element(m: *const Model, local: h.Local, index: Int) ?Int {
        if (index < 0 or index >= m.length(local)) return null;
        for (m.args) |*p| {
            if (p.local == local and p.part == .element and p.field == @as(usize, @intCast(index))) return p.value;
        }
        unreachable;
    }

    /// Runs `body` once and says whether its loop `e` goes on. Null if that is not known or something further out goes
    /// on.
    fn turn(m: *Model, e: h.Expr, body: h.Expr, depth: usize) ?bool {
        if (m.passes(body, depth - 1)) return true;
        const jump = m.jump orelse return null;
        if (jump.loop != e) return null;
        m.jump = null;
        return jump.again;
    }

    /// `for i in a..b` and `for x in xs`, which lowering wrote as calls of the library's iterators.
    fn each(m: *Model, e: h.Expr, depth: usize) bool {
        const outer = m.b.exprs[@backingInt(e)].match;
        const input = m.b.exprs[@backingInt(outer.value)];
        if (input != .call) return false;
        const head = m.b.exprs[@backingInt(m.b.list(input.call.args)[0])];
        const loop = m.b.list(outer.arms)[0].body;
        if (head != .use_temp or m.b.exprs[@backingInt(loop)] != .loop) return false;
        const step = m.b.exprs[@backingInt(m.b.exprs[@backingInt(loop)].loop.body)];
        if (step != .match) return false;
        const some = m.b.list(step.match.arms)[0];
        const pat = m.b.pats[@backingInt(m.b.list(m.b.pats[@backingInt(some.pat)].tuple_struct.elems)[0])];
        if (pat != .wild and (pat != .bind or pat.bind.sub != .none)) return false;
        const over = m.b.exprs[@backingInt(head.use_temp)];
        const xs = m.slice(head.use_temp);
        var at: Int = 0;
        var end: Int = undefined;
        if (xs) |local| {
            end = m.length(local);
        } else {
            if (over != .struct_ or over.struct_.path.base != .lang or over.struct_.path.base.lang != .Range) {
                return false;
            }
            const fields = over.struct_.fields;
            at = m.eval(m.b.field_inits[fields.start].value, depth - 1) orelse return false;
            end = m.eval(m.b.field_inits[fields.start + 1].value, depth - 1) orelse return false;
        }
        while (at < end) : (at += 1) {
            if (m.fuel == 0) return false;
            m.fuel -= 1;
            const mark = m.bound;
            defer m.bound = mark;
            if (pat == .bind and !m.bind(pat.bind.local, if (xs) |local| m.element(local, at).? else at)) return false;
            if (!(m.turn(loop, some.body, depth) orelse return false)) return true;
        }
        return true;
    }

    /// Runs the statements of a block. The caller ends their bindings.
    fn statements(m: *Model, list: []const h.Stmt, depth: usize) bool {
        for (list) |stmt| switch (stmt) {
            .expr => |x| if (!m.passes(x.value, depth - 1)) return false,
            .let => |x| {
                const pat = m.b.pats[@backingInt(x.pat)];
                if (x.else_ != .none or x.assigned or pat != .bind or pat.bind.sub != .none or pat.bind.mode.by_ref) {
                    return false;
                }
                if (!m.bind(
                    pat.bind.local,
                    m.eval(x.init.unwrap() orelse return false, depth - 1) orelse return false,
                )) {
                    return false;
                }
            },
            .item => return false,
        };
        return true;
    }

    fn store(m: *Model, place: h.Expr, v: Int) bool {
        const i = @backingInt(place);
        const node = m.b.exprs[i];
        if (node != .local or m.b.locals[@backingInt(node.local)].through or m.t.adjust_at[i] != m.t.adjust_at[i + 1]) {
            return false;
        }
        for (m.bindings[0..m.bound]) |*binding| {
            if (binding.local == node.local) {
                binding.value = v;
                return true;
            }
        }
        return false;
    }

    /// Whether the code after `e`, whose value nothing uses, runs. False with `left` and `jump` unset if that is not
    /// known.
    fn passes(m: *Model, e: h.Expr, depth: usize) bool {
        if (depth == 0 or m.fuel == 0) return false;
        m.fuel -= 1;
        const i = @backingInt(e);
        switch (m.b.exprs[i]) {
            .return_ => |x| {
                const given = x.unwrap() orelse return false;
                const shown = if (m.fails) success(m.b, given) else given;
                if (shown) |v| m.left = .{ .value = m.eval(v, depth - 1) orelse return false } else m.left = .none;
            },
            .break_ => |x| if (x.value == .none) {
                m.jump = .{ .loop = x.label, .again = false };
            },
            .continue_ => |label| m.jump = .{ .loop = label, .again = true },
            .tuple => |x| return x.len == 0,
            .assign => |x| return m.t.resolution[i] == .builtin and
                m.store(x.lhs, m.eval(x.rhs, depth - 1) orelse return false),
            .assign_op => |x| {
                const d = Domain.of(m.t.expr_ty[@backingInt(x.lhs)], m.ts.word()) orelse return false;
                if (m.t.resolution[i] != .builtin) return false;
                const l = m.eval(x.lhs, depth - 1) orelse return false;
                const r = m.eval(x.rhs, depth - 1) orelse return false;
                return m.store(x.lhs, d.fit(arithmetic(x.op, l, r, d) orelse return false) orelse return false);
            },
            .loop => |x| {
                while (m.fuel != 0) {
                    if (!(m.turn(e, x.body, depth) orelse return false)) return true;
                }
                return false;
            },
            .match => |x| return x.source == .for_ and m.each(e, depth),
            .if_ => |x| {
                const taken = (m.eval(x.cond, depth - 1) orelse return false) == 1;
                m.edge(i, taken);
                return m.passes(if (taken) x.then else x.else_.unwrap() orelse return true, depth - 1);
            },
            .block => |x| {
                if (x.labelled) return false;
                const mark = m.bound;
                defer m.bound = mark;
                if (!m.statements(m.b.list(x.stmts), depth)) return false;
                return m.passes(x.tail.unwrap() orelse return true, depth - 1);
            },
            else => return m.eval(e, depth - 1) != null,
        }
        return false;
    }

    fn arithmetic(op: h.Op, l: Int, r: Int, d: Domain) ?Int {
        return switch (op) {
            .and_, .or_ => r,
            .eq => @intFromBool(l == r),
            .ne => @intFromBool(l != r),
            .lt => @intFromBool(l < r),
            .le => @intFromBool(l <= r),
            .gt => @intFromBool(l > r),
            .ge => @intFromBool(l >= r),
            .add => l + r,
            .sub => l - r,
            .mul => std.math.mul(Int, l, r) catch return null,
            .div, .rem => if (r == 0 or (l == d.lo and r == -1))
                return null
            else if (op == .div)
                @divTrunc(l, r)
            else
                @rem(l, r),
            .bit_and => l & r,
            .bit_or => l | r,
            .bit_xor => l ^ r,
            .shl, .shr => null,
        };
    }

    fn eval(m: *Model, e: h.Expr, depth: usize) ?Int {
        const i = @backingInt(e);
        if (m.t.expr_ty[i] == ty.Term.never) {
            _ = m.passes(e, depth);
            return null;
        }
        return if (m.t.adjust_at[i] == m.t.adjust_at[i + 1]) m.value(e, depth) else null;
    }

    /// The value of `e` before its adjustments, for which the caller answers.
    fn value(m: *Model, e: h.Expr, depth: usize) ?Int {
        if (depth == 0 or m.fuel == 0) return null;
        m.fuel -= 1;
        const i = @backingInt(e);
        const d = Domain.of(m.t.expr_ty[i], m.ts.word()) orelse return null;
        if (m.b.exprs[i] == .call) return d.fit(m.invoke(i, depth) orelse return null);
        if (m.b.exprs[i] == .method) {
            if (m.t.resolution[i] != .item or m.measure == null or m.t.resolution[i].item.def != m.measure.?) {
                return null;
            }
            return m.length(m.slice(m.b.exprs[i].method.receiver) orelse return null);
        }
        if (m.t.resolution[i] == .item) return null;
        const v: Int = switch (m.b.exprs[i]) {
            .lit => |l| switch (l) {
                .bool => |x| @intFromBool(x),
                .int => |x| x.value,
                .byte => |x| x,
                .float, .char, .str, .byte_str, .c_str => return null,
            },
            .local => |l| if (entered(m.b, l)) |k|
                m.entries[k] orelse return null
            else
                m.known(valueOf(m.b, m.t, e) orelse return null) orelse return null,
            inline .field, .index => |x, tag| blk: {
                if (tag == .index) if (m.slice(x.value)) |local|
                    break :blk m.element(local, m.eval(x.index, depth - 1) orelse return null) orelse return null;
                if (m.record.projection(m, i, m.result)) |j| break :blk m.fields[j];
                const base = valueOf(m.b, m.t, x.value) orelse return null;
                const field: usize = if (m.b.exprs[i] == .index)
                    std.math.cast(usize, m.eval(m.b.exprs[i].index.index, depth - 1) orelse return null) orelse
                        return null
                else if (m.t.resolution[i] == .field) m.t.resolution[i].field else return null;
                for (m.args) |*arg| {
                    if (arg.local == base and arg.field == field) break :blk arg.value;
                }
                return null;
            },
            .block => |x| blk: {
                const mark = m.bound;
                defer m.bound = mark;
                if (!m.statements(m.b.list(x.stmts), depth)) return null;
                break :blk m.eval(x.tail.unwrap() orelse return null, depth - 1) orelse return null;
            },
            .if_ => |x| blk: {
                const taken = (m.eval(x.cond, depth - 1) orelse return null) == 1;
                m.edge(i, taken);
                break :blk m.eval(if (taken) x.then else x.else_.unwrap() orelse return null, depth - 1) orelse
                    return null;
            },
            .unary => |x| switch (x.op) {
                .neg => -(m.eval(x.value, depth - 1) orelse return null),
                .not => if (d.boolean) 1 - (m.eval(x.value, depth - 1) orelse return null) else return null,
                .deref => blk: {
                    if (valueOf(m.b, m.t, e)) |l| break :blk m.known(l) orelse return null;
                    const n = m.b.exprs[@backingInt(x.value)];
                    if (n != .local) return null;
                    break :blk if (m.result == n.local) m.out else m.known(n.local) orelse return null;
                },
            },
            .binary => |x| blk: {
                const l = m.eval(x.lhs, depth - 1) orelse return null;
                if (x.op == .and_ or x.op == .or_) m.edge(i, l != 0);
                if (x.op == .and_ and l == 0) break :blk 0;
                if (x.op == .or_ and l == 1) break :blk 1;
                const r = m.eval(x.rhs, depth - 1) orelse return null;
                break :blk arithmetic(x.op, l, r, d) orelse return null;
            },
            // Between integers a cast keeps the low bits.
            .cast => |x| @mod((m.eval(x.value, depth - 1) orelse return null) - d.lo, d.hi - d.lo + 1) + d.lo,
            .path,
            .assign,
            .assign_op,
            .assign_pat,
            .borrow,
            .call,
            .method,
            .let_,
            .match,
            .loop,
            .const_block,
            .break_,
            .continue_,
            .return_,
            .become_,
            .pin_mut,
            .task_context,
            .suspend_,
            .yield_,
            .closure,
            .tuple,
            .array,
            .repeat,
            .struct_,
            .offset_of,
            .format,
            .asm_,
            .use_temp,
            .inline_for,
            .member,
            .downcast,
            .zero_sized,
            .err,
            => return null,
        };
        return d.fit(v);
    }

    const Attempt = enum { excluded, unknown, pass, fail };

    fn attempt(m: *Model, clause: h.Body.Contract) Attempt {
        m.fuel = 1024;
        m.novel = false;
        m.result = null;
        m.bound = 0;
        for (m.b.params) |id| {
            const bound = m.b.pats[@backingInt(id)].bind;
            if (bound.mode.is_mut) if (m.known(bound.local)) |v| if (!m.bind(bound.local, v)) return .unknown;
        }
        for (m.b.contracts) |pre| {
            if (!pre.native or pre.ensures) continue;
            const accepted = (m.eval(pre.condition, 64) orelse return .unknown) == 1;
            m.edge(@backingInt(pre.condition), accepted);
            if (!accepted) return .excluded;
        }
        m.left = null;
        m.jump = null;
        m.fails = clause.success;
        for (m.b.befores, 0..) |entry, i| {
            if (i < m.entries.len) m.entries[i] = m.eval(entry.value, 64);
        }
        const shown = if (clause.success) success(m.b, m.b.value) orelse return .unknown else m.b.value;
        if (m.record.fields.len != 0) {
            for (m.record.fields, 0..) |init, j| m.fields[j] = m.eval(init.value, 64) orelse return .unknown;
        } else {
            m.out = m.eval(shown, 64) orelse switch (m.left orelse return .unknown) {
                .value => |v| v,
                // The condition says nothing of an error.
                .none => return .pass,
            };
        }
        m.left = null;
        if (clause.law) return if (m.out == 1) .pass else .fail;
        const question = Question.of(m.b, clause) orelse return .unknown;
        m.result = question.result;
        return if ((m.eval(question.condition, 64) orelse return .unknown) == 0) .fail else .pass;
    }

    fn shrink(m: *Model, clause: h.Body.Contract) void {
        var left: usize = 2 * budget;
        var smaller = true;
        // One pass halves its steps, which can end above the smallest value.
        while (smaller) {
            smaller = false;
            for (m.args) |*p| {
                var step = p.value;
                while (step != 0 and left > 0) : (step = @divTrunc(step, 2)) {
                    left -= 1;
                    const old = p.value;
                    p.value -= step;
                    if (@abs(p.value) >= @abs(old) or m.attempt(clause) != .fail) p.value = old else smaller = true;
                }
            }
        }
    }

    fn call(m: *Model, a: A, name: []const u8) ![]const u8 {
        var w: std.Io.Writer.Allocating = .init(a);
        try w.writer.print("{s}(", .{name});
        var shown: usize = 0;
        for (m.args, 0..) |*p, i| {
            if (p.part == .element and p.field.? >= m.length(p.local)) continue;
            if (shown != 0 and m.args[i - 1].part != .length) try w.writer.writeAll(", ");
            shown += 1;
            if (p.part == .length) {
                try w.writer.print("{s}{s}", .{ p.prefix, if (p.value == 0) "]" else "" });
                continue;
            }
            try w.writer.writeAll(p.prefix);
            if (p.label.len != 0) try w.writer.print("{s}: ", .{p.label});
            if (p.domain.boolean) {
                try w.writer.writeAll(if (p.value == 0) "false" else "true");
            } else {
                try w.writer.print("{d}", .{p.value});
            }
            try w.writer.writeAll(p.suffix);
            if (p.part == .element and p.field.? + 1 == m.length(p.local)) try w.writer.writeByte(']');
        }
        try w.writer.writeByte(')');
        return w.written();
    }
};

/// Translate only total primitive operations. In particular the optimizer's
/// mathematical sum is not the source sum until its range fits the type.
const Proof = struct {
    m: *Model,
    table: terms.Terms,
    facts: terms.Facts = .{},
    output: ?terms.Id = null,
    fields: [Record.limit]terms.Id = undefined,
    binding: ?h.Local = null,

    fn term(p: *Proof, e: h.Expr, depth: usize) anyerror!?terms.Id {
        if (depth == 0) return null;
        const i = @backingInt(e);
        const t = p.m.t;
        const b = p.m.b;
        const d = Domain.of(t.expr_ty[i], p.m.ts.word()) orelse return null;
        if (t.adjust_at[i] != t.adjust_at[i + 1] or t.resolution[i] == .item) return null;
        const s = &p.table;
        if (p.m.record.projection(p.m, i, p.binding)) |j| return p.fields[j];
        if (b.exprs[i] == .local) if (entered(b, b.exprs[i].local)) |k| return p.term(b.befores[k].value, depth - 1);
        if (valueOf(b, t, e)) |l| {
            if (p.binding == l) return p.output;
            // A proof only needs the parameters it reads. The finite model
            // must instead construct every argument, including capabilities.
            for (b.params) |pat_id| {
                const j = @backingInt(pat_id);
                const pat = b.pats[j];
                if (pat != .bind or pat.bind.sub != .none or pat.bind.local != l) continue;
                const input = parameterType(p.m.ts, b, l, t.pat_ty[j]) orelse return null;
                if (input != t.expr_ty[i]) return null;
                return try s.make(.{ .kind = .free, .b = @backingInt(l), .lo = d.lo, .hi = d.hi });
            }
            return null;
        }
        switch (b.exprs[i]) {
            .lit => {
                p.m.fuel = 1;
                return try s.int(p.m.eval(e, 1) orelse return null);
            },
            .block => |x| if (x.stmts.len == 0) return p.term(x.tail.unwrap() orelse return null, depth - 1),
            .unary => |x| switch (x.op) {
                .deref => {
                    const n = b.exprs[@backingInt(x.value)];
                    if (n == .local and p.binding == n.local) return p.output;
                },
                .not => if (d.boolean) {
                    const v = try p.term(x.value, depth - 1) orelse return null;
                    return try s.truth(.not, v, v);
                },
                .neg => return null,
            },
            .binary => |x| {
                const l = try p.term(x.lhs, depth - 1) orelse return null;
                const r = try p.term(x.rhs, depth - 1) orelse return null;
                const k: terms.Kind = switch (x.op) {
                    .eq => return try s.truth(.eq, l, r),
                    .ne => return try s.truth(.not, try s.truth(.eq, l, r), r),
                    .lt => return try s.truth(.lt, l, r),
                    .le => return try s.truth(.le, l, r),
                    .gt => return try s.truth(.lt, r, l),
                    .ge => return try s.truth(.le, r, l),
                    .and_ => return try s.truth(.both, l, r),
                    .add => .add,
                    .sub => .sub,
                    .mul => .mul,
                    .rem => .rem,
                    .div => .div,
                    .bit_and => .bit_and,
                    .bit_or => .bit_or,
                    .bit_xor, .shl, .shr, .or_ => return null,
                };
                s.ask();
                const bound = s.result(&p.facts, k, l, r, terms.Terms.deep) orelse return null;
                if (bound.lo < d.lo or bound.hi > d.hi) return null;
                return try s.op(k, l, r, d.lo, d.hi);
            },
            .local,
            .if_,
            .path,
            .assign,
            .assign_op,
            .assign_pat,
            .borrow,
            .cast,
            .call,
            .method,
            .field,
            .index,
            .let_,
            .match,
            .loop,
            .const_block,
            .break_,
            .continue_,
            .return_,
            .become_,
            .pin_mut,
            .task_context,
            .suspend_,
            .yield_,
            .closure,
            .tuple,
            .array,
            .repeat,
            .struct_,
            .offset_of,
            .format,
            .asm_,
            .use_temp,
            .inline_for,
            .member,
            .downcast,
            .zero_sized,
            .err,
            => return null,
        }
        return null;
    }

    fn proves(p: *Proof, clause: h.Body.Contract) !bool {
        const b = p.m.b;
        for (b.contracts) |pre| {
            if (!pre.native or pre.ensures) continue;
            const id = try p.term(pre.condition, 64) orelse return false;
            p.table.ask();
            if (!try p.table.assume(&p.facts, id, 1, true)) return false;
        }
        const given = if (clause.success) success(b, b.value) orelse return false else b.value;
        if (p.m.record.fields.len != 0) {
            for (p.m.record.fields, 0..) |init, j| {
                p.fields[j] = try p.term(init.value, 64) orelse return false;
            }
        } else {
            p.output = try p.term(given, 64) orelse return false;
        }
        if (clause.law) {
            p.table.ask();
            return p.table.decide(&p.facts, p.output.?) == true;
        }
        const question = Question.of(b, clause) orelse return false;
        p.binding = question.result;
        const id = try p.term(question.condition, 64) orelse return false;
        p.table.ask();
        return p.table.decide(&p.facts, id) == true;
    }
};

/// Flatten small products in declaration order. Private constructors, attributes
/// that could constrain the representation and unknown domains stop generation.
fn reflect(a: A, ts: ty.Types, q: anytype, b: *const h.Body, t: *const Typed, slots: []Input) !?[]Input {
    var used: usize = 0;
    for (b.params) |id| {
        const i = @backingInt(id);
        const pat = b.pats[i];
        if (pat != .bind or pat.bind.sub != .none or used == slots.len) return null;
        const local = pat.bind.local;
        const v = parameterType(ts, b, local, t.pat_ty[i]) orelse return null;
        const lent = ts.get(v);
        const list = if (lent == .ref and lent.ref.mutability == .not) ts.get(lent.ref.ty) else lent;
        if (list == .slice) {
            if (Input.longest + 1 > slots.len - used) return null;
            const domain = Domain.of(list.slice.elem, ts.word()) orelse return null;
            slots[used] = .{
                .local = local,
                .field = 0,
                .part = .length,
                .prefix = if (lent == .ref) "&[" else "[",
                .domain = .{ .lo = 0, .hi = Input.longest, .boolean = false },
            };
            for (slots[used + 1 ..][0..Input.longest], 0..) |*slot, j| {
                slot.* = .{ .local = local, .field = j, .part = .element, .domain = domain };
            }
            used += Input.longest + 1;
            continue;
        }
        if (Domain.of(v, ts.word())) |d| {
            slots[used] = .{ .local = local, .domain = d };
            used += 1;
            continue;
        }
        const start = used;
        const k = ts.get(v);
        if (k == .adt) {
            const def = k.adt.def;
            if (q.parent(def) != q.parent(b.owner) or k.adt.args != ty.Term.no_args or q.attrs(def).len != 0) {
                return null;
            }
            const info = try q.adt(def);
            if (info.kind != .struct_ or info.sealed or info.flags.unsafe_fields or info.variants[0].shape != .record) {
                return null;
            }
            const fields = info.variants[0].fields;
            if (fields.len == 0 or fields.len > slots.len - used) return null;
            for (fields, 0..) |field, j| {
                if (q.column(field, .vis) != .public) return null;
                slots[used] = .{
                    .local = local,
                    .field = j,
                    .domain = Domain.of(try q.typeOf(field), ts.word()) orelse return null,
                    .label = q.text(q.name(field)),
                };
                used += 1;
            }
            slots[start].prefix = try std.fmt.allocPrint(a, "{s} {{ ", .{q.text(q.name(def))});
            slots[used - 1].suffix = " }";
        } else if (k == .tuple and k.tuple.names == .empty) {
            const fields = ts.items(k.tuple.elems);
            if (fields.len == 0 or fields.len > slots.len - used) return null;
            for (fields, 0..) |field, j| {
                slots[used] = .{
                    .local = local,
                    .field = j,
                    .domain = Domain.of(field.term(), ts.word()) orelse return null,
                };
                used += 1;
            }
            slots[start].prefix = "(";
            slots[used - 1].suffix = if (fields.len == 1) ",)" else ")";
        } else if (k == .array) {
            const len = ts.get(k.array.len);
            if (len != .ct_int or len.ct_int.w1 | len.ct_int.w2 | len.ct_int.w3 != 0) return null;
            const n = len.ct_int.w0;
            if (n == 0 or n > slots.len - used) return null;
            const domain = Domain.of(k.array.elem, ts.word()) orelse return null;
            for (0..n) |j| {
                slots[used] = .{ .local = local, .field = j, .domain = domain };
                used += 1;
            }
            slots[start].prefix = "[";
            slots[used - 1].suffix = "]";
        } else return null;
    }
    return slots[0..used];
}

const Impl = query.Impl;
const Def = @import("../ids.zig").Def;

/// Ask for the typed source of direct helpers only. This records a body read
/// for invalidation. The same bounded interpreter must understand every
/// operation on the path. No native function or effect is dispatched.
fn helpers(
    a: A,
    ts: ty.Types,
    q: anytype,
    b: *const h.Body,
    t: *const Typed,
    implementation: ?*const Impl,
) A.Error![]const ?*const stored.Checked.Body {
    const calls = try a.alloc(?*const stored.Checked.Body, b.exprs.len);
    @memset(calls, null);
    var left: usize = 8;
    var solved: @import("../types/solve/root.zig").Cache = .{};
    for (b.exprs, 0..) |node, i| {
        if (node != .call) continue;
        const j = @backingInt(node.call.callee);
        if (b.exprs[j] != .path or t.adjust_at[j] != t.adjust_at[j + 1]) continue;
        const ty_ = ts.get(t.expr_ty[j]);
        if (ty_ != .fn_def) continue;
        const target = ty_.fn_def.def;
        if (t.resolution[i] == .item and t.resolution[i].item.def != target) continue;
        const d = if (implementation) |imp| blk: {
            if (q.kind(target) != .assoc_fn or q.parent(target) != imp.trait.?.def) continue;
            const args = ts.items(ty_.fn_def.args);
            if (args.len != 1) continue;
            const receiver = ts.get(args[0].term());
            if (receiver != .param or receiver.param.index != 0) continue;
            break :blk imp.provides(q, target) orelse continue;
        } else blk: {
            if (ty_.fn_def.args != ty.Term.no_args or target.crate != b.owner.crate or q.kind(target) != .fn_) continue;
            break :blk target;
        };
        if (d == b.owner) continue;
        const n = q.node(d);
        if (n != .item_fn or n.item_fn.body == .none or n.item_fn.flags.is_unsafe or n.item_fn.flags.suspends()) {
            continue;
        }
        if (left == 0) break;
        left -= 1;
        const mark = q.mark();
        defer q.forget(mark);
        const child = stored.run(a, ts, q, d, &solved) catch |err| {
            if (err == error.OutOfMemory) return error.OutOfMemory;
            continue;
        };
        if (q.since(mark) != null or child.t.faults.len != 0 or child.h.hasContracts()) continue;
        const saved = try a.create(stored.Checked.Body);
        saved.* = child;
        calls[i] = saved;
    }
    return calls;
}

fn searchFor(
    a: A,
    scratch: A,
    ts: ty.Types,
    q: anytype,
    b: *const h.Body,
    t: *const Typed,
    name: []const u8,
    implementation: ?*const Impl,
    settled: []const bool,
) A.Error![]const Finding {
    for (b.contracts) |c| {
        if (c.law or (c.native and c.ensures)) break;
    } else return &.{};
    var findings: ArrayList(Finding) = .empty;
    const slots = try scratch.alloc(Input, 8);
    const inputs = reflect(scratch, ts, q, b, t, slots) catch |err|
        if (err == error.OutOfMemory) return error.OutOfMemory else null;
    const supported = inputs != null;
    const args = inputs orelse slots[0..0];
    var total: usize = 1;
    for (args) |*p| {
        const d = p.domain;
        total = @min(budget + 1, total * @as(usize, @intCast(@min(budget + 1, d.hi - d.lo + 1))));
        // Longer slices are never tried, so these inputs prove nothing.
        if (p.part != .whole) total = budget + 1;
    }
    var model: Model = .{ .ts = ts, .args = args, .b = b, .t = t, .measure = q.lang(.slice_len_fn) };
    for (b.contracts, 0..) |clause, index_of_clause| {
        if (!clause.law and (!clause.native or !clause.ensures)) continue;
        var finding: Finding = .{
            .law = clause.law,
            .index = @intCast(index_of_clause),
            .origin = clause.origin,
            .tried = 0,
            .call = "",
        };
        model.record = Record.result(q, &model, clause) catch |err|
            if (err == error.OutOfMemory) return error.OutOfMemory else .{};
        var proof: Proof = .{ .m = &model, .table = .{ .a = scratch } };
        if ((settled.len != 0 and settled[index_of_clause]) or
            b.params.len <= slots.len and
                (proof.proves(clause) catch |err| if (err == error.OutOfMemory) return error.OutOfMemory else false))
        {
            finding.proof = .range;
            try findings.append(a, finding);
            continue;
        }
        if (supported and model.calls.len == 0) model.calls = try helpers(scratch, ts, q, b, t, implementation);
        if (clause.law and supported and Fold.proves(&model)) {
            finding.proof = .operation;
            try findings.append(a, finding);
            continue;
        }
        if (supported) {
            for (args) |*p| {
                if (p.len == 0) p.generate(b);
            }
        }

        var complete = supported and total <= budget;
        // Keep inputs opening a new edge. Change one argument at a time
        // around them without disturbing exhaustive mixed-radix traversal.
        var seeds: [32][8]Int = undefined;
        var count: usize = 0;
        if (supported and total > budget) {
            if (model.edges.len == 0) model.edges = try scratch.alloc(u2, b.exprs.len);
            @memset(model.edges, 0);
        }
        const grid: Grid = if (supported) .of(args) else .{};
        if (supported) {
            for (finding.seed..grid.count + @min(total, budget)) |round| {
                const k = round -| grid.count;
                if (round < grid.count) {
                    if (!grid.set(args, round)) continue;
                } else for (args, 0..) |*p, i| {
                    var index = k;
                    for (args[0..i]) |before| index /= before.len;
                    const digit = if (total <= budget)
                        index % p.len
                    else if (k < 3)
                        k % p.len
                    else
                        (k * (2 * i + 1) + i * (k / 4)) % p.len;
                    p.value = p.values[digit];
                }
                if (k >= 32 and count != 0 and k % 2 == 1 and args.len > 1) {
                    const seed = &seeds[(k / 2) % count];
                    for (args, 0..) |*p, j| {
                        p.value = if (j == (k / 2 / count) % args.len) p.values[((k - 32) / 2) % p.len] else seed[j];
                    }
                }
                const answer = model.attempt(clause);
                if (model.novel and count < seeds.len) {
                    for (args, 0..) |*p, j| seeds[count][j] = p.value;
                    count += 1;
                }
                switch (answer) {
                    .excluded => continue,
                    .unknown => complete = false,
                    .pass => finding.tried += 1,
                    .fail => {
                        finding.tried += 1;
                        model.shrink(clause);
                        finding.call = model.call(a, name) catch return error.OutOfMemory;
                        break;
                    },
                }
            }
        }
        if (complete and finding.call.len == 0) finding.proof = .all_values;
        try findings.append(a, finding);
    }
    return findings.items;
}

test "rust.contracts small domains enumerate every distinct value" {
    for ([_]ty.Prim{ .bool, .i8, .u8 }) |p| {
        var x: Input = .{ .domain = Domain.of(.prim(p), 8).?, .local = @fromBackingInt(0) };
        var b: h.Body = undefined;
        b.exprs = &.{};
        x.generate(&b);
        try std.testing.expectEqual(if (p == .bool) @as(usize, 2) else budget, x.len);
    }
}

/// Compare multiplicities of the input locals under one homogeneous,
/// associative and commutative operator. A checked add is not a wrapping add.
/// Only empty blocks and primitive locals can disappear during normalization.
const Fold = struct {
    b: *const h.Body,
    t: *const Typed,
    word: ty.Term,
    op: ?laws.Operation = null,
    counts: [8]i16 = @splat(0),
    fuel: usize = 128,

    fn strip(f: *Fold, start: h.Expr) ?h.Expr {
        var e = start;
        while (f.fuel != 0) {
            f.fuel -= 1;
            const i = @backingInt(e);
            if (f.t.adjust_at[i] != f.t.adjust_at[i + 1]) return null;
            const node = f.b.exprs[i];
            if (node != .block) return e;
            if (node.block.stmts.len != 0) return null;
            e = node.block.tail.unwrap() orelse return null;
        }
        return null;
    }

    fn parameter(f: *Fold, e: h.Expr) ?usize {
        const i = @backingInt(f.strip(e) orelse return null);
        const node = f.b.exprs[i];
        if (node != .local or f.t.expr_ty[i] != f.word) return null;
        for (f.b.params, 0..) |p, j| {
            const pat = f.b.pats[@backingInt(p)];
            if (pat == .bind and pat.bind.sub == .none and pat.bind.local == node.local) return j;
        }
        return null;
    }

    fn primitive(f: *Fold) ?laws.Operation {
        if (f.b.params.len != 2) return null;
        const i = @backingInt(f.strip(f.b.value) orelse return null);
        const root = f.b.exprs[i];
        if (f.t.expr_ty[i] != f.word) return null;
        if (root == .binary and f.t.resolution[i] == .builtin) {
            const a = f.parameter(root.binary.lhs) orelse return null;
            const b = f.parameter(root.binary.rhs) orelse return null;
            if (a == b) return null;
            return bits(root.binary.op);
        }
        if (root != .if_) return null;
        const j = @backingInt(f.strip(root.if_.cond) orelse return null);
        const cmp = f.b.exprs[j];
        if (cmp != .binary or f.t.resolution[j] != .builtin) return null;
        const a = f.parameter(cmp.binary.lhs) orelse return null;
        const b = f.parameter(cmp.binary.rhs) orelse return null;
        const yes = f.parameter(root.if_.then) orelse return null;
        const no = f.parameter(root.if_.else_.unwrap() orelse return null) orelse return null;
        if (a == b or yes == no) return null;
        const op = cmp.binary.op;
        if (op == .lt or op == .le) return if (a == yes) .minimum else .maximum;
        if (op == .gt or op == .ge) return if (a == yes) .maximum else .minimum;
        return null;
    }

    fn bits(op: h.Op) ?laws.Operation {
        if (op == .bit_or) return .bit_or;
        if (op == .bit_and) return .bit_and;
        if (op == .bit_xor) return .bit_xor;
        return null;
    }

    fn visit(f: *Fold, m: *Model, e: h.Expr, sign: i16, depth: usize) bool {
        if (depth == 0) return false;
        const i = @backingInt(f.strip(e) orelse return false);
        if (f.t.expr_ty[i] != f.word) return false;
        const n = f.b.exprs[i];
        if (n == .local) {
            const j = f.parameter(e) orelse return false;
            f.counts[j] += sign;
            return true;
        }
        var op: laws.Operation = undefined;
        var left: h.Expr = undefined;
        var right: h.Expr = undefined;
        if (n == .binary and f.t.resolution[i] == .builtin) {
            op = bits(n.binary.op) orelse return false;
            left = n.binary.lhs;
            right = n.binary.rhs;
        } else if (n == .call and m.calls.len != 0) {
            const helper = m.calls[i] orelse return false;
            const args = f.b.list(n.call.args);
            if (args.len != 2) return false;
            var child: Fold = .{ .b = &helper.h, .t = &helper.t, .word = f.word };
            op = child.primitive() orelse return false;
            left = args[0];
            right = args[1];
        } else return false;
        if (f.op != null and f.op.? != op) return false;
        f.op = op;
        return f.visit(m, left, sign, depth - 1) and f.visit(m, right, sign, depth - 1);
    }

    fn proves(m: *Model) bool {
        if (m.b.params.len > 8) return false;
        var f: Fold = .{ .b = m.b, .t = m.t, .word = .err };
        const i = @backingInt(f.strip(m.b.value) orelse return false);
        const n = m.b.exprs[i];
        if (n != .binary or n.binary.op != .eq or m.t.resolution[i] != .builtin) return false;
        f.word = m.t.expr_ty[@backingInt(n.binary.lhs)];
        _ = Domain.of(f.word, 8) orelse return false;
        if (!f.visit(m, n.binary.lhs, 1, 32) or !f.visit(m, n.binary.rhs, -1, 32)) return false;
        for (f.counts) |count| if (count != 0) return false;
        const op = f.op orelse return false;
        return op.unordered().permitsRewrite();
    }
};

fn isSelf(k: anytype) bool {
    return k == .param and k.param.index == 0;
}

pub fn premises(a: A, body: *const h.Body) A.Error![]const u32 {
    var indices: ArrayList(u32) = .empty;
    for (body.contracts, 0..) |c, i| {
        if (c.native and !c.ensures) try indices.append(a, @intCast(i));
    }
    return indices.items;
}

pub const Obligation = struct { declaration: Def, finding: Finding, assumes: []const u32 };

/// Check the trait's original predicate even if the impl shadows it. Only substitute Self and a shared reference to it,
/// which is how a lent Self arrives. A generic term, associated type or unresolved dispatch remains outside the model
/// and cannot produce proof.
pub fn obligations(a: A, scratch: A, ts: ty.Types, q: anytype, d: Def) ![]const Obligation {
    const imp = try q.impl(d);
    const tr = imp.trait orelse return &.{};
    if (tr.polarity != .positive) return &.{};
    const registry = &q.db.crates.inReuseKey()[tr.def.crate].builtins.attributes.contracts;
    if (registry.count() == 0) return &.{};
    var out: ArrayList(Obligation) = .empty;
    for ((try q.trait(tr.def)).items) |item| {
        if (q.kind(item) != .assoc_fn) continue;
        for (q.attrs(item)) |attr| {
            const clause = registry.get(attr) orelse continue;
            if (clause.law) break;
        } else continue;
        const previous = q.current;
        defer q.current = previous;
        q.current = item.owner();
        var solved: @import("../types/solve/root.zig").Cache = .{};
        const body = try stored.run(scratch, ts, q, item, &solved);
        if (body.t.faults.len != 0) continue;
        var t = body.t;
        const expr = try scratch.dupe(ty.Term, t.expr_ty);
        const pat = try scratch.dupe(ty.Term, t.pat_ty);
        for ([_][]ty.Term{ expr, pat }) |slots| {
            for (slots) |*slot| {
                const k = ts.get(slot.*);
                if (isSelf(k)) slot.* = imp.self;
                if (k == .ref and k.ref.mutability == .not and isSelf(ts.get(k.ref.ty)))
                    slot.* = try ts.make(.{ .ref = .{ .ty = imp.self, .region = k.ref.region, .mutability = .not } });
            }
        }
        t.expr_ty = expr;
        t.pat_ty = pat;
        q.current = d.owner();
        for (try searchFor(a, scratch, ts, q, &body.h, &t, q.text(q.name(item)), imp, &.{})) |finding| {
            if (finding.law) {
                try out.append(a, .{ .declaration = item, .finding = finding, .assumes = try premises(a, &body.h) });
            }
        }
    }
    return out.items;
}

/// A total primitive term has no calls, loops or effects. Require scalar
/// parameters too, since even an unused parameter can run a destructor.
/// A contract guard itself may call or panic. Leave those bodies open.
pub fn totalScalar(scratch: A, ts: ty.Types, b: *const h.Body, t: *const Typed) A.Error!bool {
    if (b.contracts.len != 0 or b.params.len > 8 or t.faults.len != 0) return false;
    for (b.params) |id| {
        const i = @backingInt(id);
        const pat = b.pats[i];
        if (pat != .bind or pat.bind.sub != .none or Domain.of(t.pat_ty[i], ts.word()) == null) return false;
    }
    var model: Model = .{ .ts = ts, .args = &.{}, .b = b, .t = t };
    var proof: Proof = .{ .m = &model, .table = .{ .a = scratch } };
    const term = proof.term(b.value, 64) catch |err|
        if (err == error.OutOfMemory) return error.OutOfMemory else return false;
    return term != null;
}
