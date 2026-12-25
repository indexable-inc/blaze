//! Track upvar uses during inference. A closure's owned locals are marked
//! when their patterns are checked, before any use in the closure body.
const std = @import("std");
const IdMap = @import("../../map.zig").Map;
const h = @import("../hir.zig");
const t = @import("../typed.zig");
const ids = @import("../../ids.zig");
const fold = @import("../../types/fold.zig");
const ty = @import("../../types/ty.zig");
const T = ty.Term;
const E = h.Expr;
const pattern = @import("pattern.zig").pattern;
const reference = @import("ops.zig").reference;
const operator = @import("operator.zig");
const ArrayList = std.ArrayList;
const meta = std.meta;
const Step = meta.Child(@FieldType(t.Capture, "path"));

const Use = struct {
    local: h.Local,
    start: usize = 0,
    end: usize = 0,
    parent: ?E = null,
    nested: ?struct { nodes: []const Place, id: usize } = null,
    /// A closure inside this one that waits for a type. It gives the places that it takes from here in `given`.
    later: ?*Scope = null,
};

/// A closure whose captures wait for a type that only the code after it names. Its signature is
/// known, so calls check their arguments at once.
const Open = struct {
    scope: *Scope,
    at: E,
    x: *const h.Closure,
    /// In `State.closures`.
    index: usize,
    /// What its place asked for. Goals took this for the kind.
    asked: ?ty.ClosureKind,
    /// How these borrow the closure depends on its kind.
    calls: ArrayList(struct { at: E, callee: E, ty: T }) = .empty,
};

pub const State = struct {
    closures: ArrayList(t.Closure) = .empty,
    index: IdMap(ids.Def, usize) = .empty,
    scope: ?*Scope = null,
    mentioned: IdMap(ids.Def, void) = .empty,
    copy_status: IdMap(ids.Def, enum { active, yes, no }) = .empty,
    /// An inner closure is before the one around it, and each before those that can hold it.
    open: ArrayList(Open) = .empty,
    waiting: IdMap(ids.Def, usize) = .empty,
    /// The body is checked: a type without a name now never gets one, and `finish` reports it.
    ended: bool = false,

    pub fn get(s: *State, d: ids.Def) !*t.Closure {
        return &s.closures.items[s.index.get(d) orelse return error.UnknownClosure];
    }
};

const Changes = struct {
    start: usize,
    borrows: IdMap(E, ty.Mutability) = .empty,
    /// The built-in dereferences inserted after an expression before any overloaded one: `self.f()` uses `*self`.
    derefs: IdMap(E, struct { n: u32 = 0, open: bool = true }) = .empty,

    fn read(s: *Changes, c: anytype) !void {
        for (c.changes.items[s.start..]) |ch| switch (ch.adjustment.kind) {
            .deref => |overloaded| {
                const seen = (try s.derefs.getOrPutValue(c.a, ch.expr, .{})).value_ptr;
                seen.open = seen.open and overloaded == null;
                seen.n += @intFromBool(seen.open);
            },
            .borrow => |b| try s.borrows.put(c.a, ch.expr, b.mutability),
            .borrow_raw => |m| try s.borrows.put(c.a, ch.expr, m),
            else => {},
        };
        s.start = c.changes.items.len;
    }
};

pub const Scope = struct {
    /// The patterns that take a place apart, by its expression. They, not the place, decide what moves.
    patterns: IdMap(E, []const h.Pat) = .empty,
    locals: IdMap(h.Local, void) = .empty,
    uses: ArrayList(Use) = .empty,

    outer: ?*Scope,
    chain: ArrayList(E) = .empty,
    changes: Changes,
    given: ArrayList(Use) = .empty,
    /// The first use that asks for more than a shared call may do, and how rustc names it.
    exceeds: ?struct { at: E, code: t.Code } = null,

    /// Whether this scope, inside `outer`, uses a local from outside `outer`.
    fn reaches(s: *const Scope, outer: *const Scope) bool {
        for (s.uses.items) |u| {
            if (u.later) |inner| {
                if (inner.reaches(outer)) return true;
                continue;
            }
            var at: *const Scope = s;
            const owned = while (at != outer) {
                at = at.outer.?;
                if (at.locals.contains(u.local)) break true;
            } else false;
            if (!owned) return true;
        }
        return false;
    }

    pub fn use(s: *Scope, c: anytype, l: h.Local, e: E) !void {
        if (s.locals.contains(l)) return;
        var i = c.depth - 1;
        var at = e;
        while (i > 0) {
            const p = c.stack[i - 1];
            const projection = switch (c.b.exprs[@backingInt(p)]) {
                .field => true,
                .index => |idx| idx.value == at,
                .unary => |u| u.op == .deref,
                else => false,
            };
            if (!projection) break;
            i -= 1;
            at = p;
        }
        const start = s.chain.items.len;
        try s.chain.appendSlice(c.a, c.stack[i..c.depth]);
        try s.uses.append(c.a, .{
            .local = l,
            .start = start,
            .end = s.chain.items.len,
            .parent = if (i > 0) c.stack[i - 1] else null,
        });
    }
};

/// How many references `whole` starts with.
fn references(c: anytype, whole: T) usize {
    var at = c.table.shallow(whole);
    var n: usize = 0;
    while (c.ts.tag(at) == .ref) : (n += 1) at = c.table.shallow(c.ts.field(at, .ref, .ty));
    return n;
}

fn capture(
    c: anytype,
    e: E,
    s: *Scope,
    changes: *Changes,
    x: *const h.Closure,
    out: *t.Closure,
    around: ?*ArrayList(Use),
) anyerror!void {
    if (s.uses.items.len != 0) try c.lambda.mentioned.put(c.a, x.def, {});
    const edition = c.b.editionAt(c.b.expr_origins[@backingInt(e)]);
    var places: Places = .{};
    try changes.read(c);
    var path: ArrayList(usize) = .empty;
    var uses: ArrayList(Use) = .empty;
    for (s.uses.items) |use| if (use.later) |inner| {
        if (!c.lambda.ended) return error.UnresolvedCapture;
        try uses.appendSlice(c.a, inner.given.items);
    } else try uses.append(c.a, use);
    const started = out.kind;
    for (uses.items) |use| {
        defer if (out.kind != started and s.exceeds == null) {
            s.exceeds = .{
                .at = if (use.nested == null) s.chain.items[use.end - 1] else e,
                .code = if (out.kind == .fn_once)
                    (if (x.kind == .async_closure) .closure_kind else .moved_capture)
                else if (use.nested == null and assigns(c, use, s.chain.items[use.start]))
                    .fixed_assignment
                else
                    .fixed_borrow,
            };
        };
        var base = c.table.shallow(c.local_ty[@backingInt(use.local)]);
        var id = try places.intern(c.a, .{ .local = use.local, .parent = null, .field = null }, base);
        var precise = edition == .rust2021 or edition == .rust2024 or edition.isBlaze();
        var indirect = false;
        var raw = false;
        // An impl of `Deref` or `Index` borrows what it is called on, and gives no place inside it.
        var called = false;
        // An index is compared with the length, whatever becomes of the element.
        var measured = false;
        // Before 2021 a closure captures each variable that it names, also where nothing reads it.
        if (!precise and use.nested == null) try places.record(c, id, out, .shared, x.by_move);
        if (use.nested) |inner| {
            // Constructing the inner closure consumes its final captures,
            // regardless of how often its body uses the same place.
            path.clearRetainingCapacity();
            var j = inner.id;
            while (inner.nodes[j].key.parent) |parent| : (j = parent)
                try path.append(c.a, j);
            while (path.pop()) |k| {
                const step = inner.nodes[k];
                if (x.by_move and step.key.field == null) break;
                id = try places.intern(c.a, .{ .local = use.local, .parent = id, .field = step.key.field }, step.ty);
            }
            const child = inner.nodes[inner.id];
            const access = if (child.mode == .value and try copied(c, child.ty)) Mode.shared else child.mode;
            try places.record(c, id, out, access, x.by_move);
            continue;
        }
        var i = use.end - 1;
        while (i > use.start) {
            i -= 1;
            const idx = @backingInt(s.chain.items[i]);
            const value = c.table.shallow(c.expr_ty[idx]);
            const op = c.b.exprs[idx];
            const steps = changes.derefs.get(s.chain.items[i + 1]);
            var left = if (steps) |d| d.n else 0;
            while (c.ts.tag(base) == .ref or (op != .unary and left != 0 and operator.contents(c, base) != null)) {
                left -|= 1;
                const boxed = operator.contents(c, base);
                const target = boxed orelse c.table.shallow(c.ts.field(base, .ref, .ty));
                if (precise and !x.by_move) {
                    id = try places.intern(c.a, .{ .local = use.local, .parent = id, .field = null }, target);
                } else {
                    precise = false;
                    indirect = indirect or boxed == null;
                }
                base = target;
                if (op == .unary) break;
            } else if (op == .unary) {
                if (operator.contents(c, base)) |target| {
                    if (precise and !x.by_move) {
                        id = try places.intern(c.a, .{ .local = use.local, .parent = id, .field = null }, target);
                    } else precise = false;
                    base = value;
                    continue;
                }
                if (c.ts.tag(base) != .ptr) {
                    precise = false;
                    called = true;
                    base = value;
                    continue;
                }
                raw = true;
                break;
            }
            if (steps) |d| {
                if (!d.open) {
                    precise = false;
                    called = true;
                }
            }
            if (op == .index) {
                precise = false;
                measured = true;
                called = called or switch (c.ts.tag(base)) {
                    .array, .slice => false,
                    else => true,
                };
            }
            if (precise and op == .field) {
                if (c.ts.tag(base) == .adt) {
                    const adt = try c.q.adt(c.ts.field(base, .adt, .def));
                    precise = adt.kind == .struct_ and adt.repr.pack == null;
                }
                if (precise) {
                    id = try places.intern(
                        c.a,
                        .{ .local = use.local, .parent = id, .field = c.resolution[idx].field },
                        value,
                    );
                }
            }
            base = value;
        }
        if (raw) {
            try places.record(c, id, out, .shared, x.by_move);
            continue;
        }
        const last = s.chain.items[use.start];
        var borrow = changes.borrows.get(last);
        var follows: usize = if (changes.derefs.get(last)) |d| d.n else 0;
        if (changes.derefs.get(last)) |d| {
            if (!d.open) {
                called = true;
            }
        }
        // A cast from a reference lends what the reference points at. `lateCasts` writes the steps, and has not run
        // yet.
        if (follows == 0 and borrow == null and c.ts.tag(base) == .ref) {
            if (use.parent) |parent| switch (c.b.exprs[@backingInt(parent)]) {
                .cast => |as| switch (c.ts.get(c.table.shallow(c.expr_ty[@backingInt(parent)]))) {
                    .ptr => |to| if (as.value == last) {
                        follows = 1;
                        borrow = to.mutability;
                    },
                    .ref => |to| if (as.value == last) {
                        follows = 1 + (references(c, base) -| references(c, c.expr_ty[@backingInt(parent)]));
                        borrow = to.mutability;
                    },
                    else => {},
                },
                else => {},
            };
        }
        for (0..follows) |_| {
            // A pointer is followed, not borrowed, and no place behind it is captured.
            if (c.ts.tag(base) == .ptr) indirect = true;
            if (c.ts.tag(base) != .ref) break;
            base = c.table.shallow(c.ts.field(base, .ref, .ty));
            if (precise and !x.by_move) {
                id = try places.intern(c.a, .{ .local = use.local, .parent = id, .field = null }, base);
            } else {
                precise = false;
                indirect = true;
            }
        }
        if (s.patterns.get(last)) |pats| {
            // These read what they are on, also where `_` looks at nothing of the result.
            if (called or measured) try places.record(c, id, out, .shared, x.by_move);
            if (!changes.borrows.contains(last)) {
                if (pats.len == 0) try places.record(c, id, out, .shared, x.by_move);
                for (pats) |pat| try places.destructure(c, id, pat, precise, indirect, x.by_move, out);
                continue;
            }
        }
        if (use.parent) |parent| switch (c.b.exprs[@backingInt(parent)]) {
            inline .assign, .assign_op => |op| if (op.lhs == last) {
                borrow = .mut;
            },
            .borrow => |op| borrow = op.mutability,
            .format => borrow = .not,
            .binary => |op| switch (op.op) {
                .eq, .ne, .lt, .le, .gt, .ge => borrow = .not,
                else => {},
            },
            .struct_ => |r| if (r.base == .value and r.base.value == last) {
                // `..x` takes the fields that are not written, and no others.
                try places.update(c, id, r, base, precise, x.by_move, out);
                continue;
            },
            else => {},
        };

        const moved = !called and borrow == null and !try copied(c, base);
        const write = borrow == .mut;
        const access: Mode = if (moved) .value else if (!write) .shared else if (indirect) .unique else .mutable;
        try places.record(c, id, out, access, x.by_move);
    }
    out.captures = try places.emit(c, if (around == null) null else s.outer, around);
}

/// What the future of an async closure holds once `out` has its captures. Unless one call uses the
/// closure up, the future borrows each place that the body names, also one that the closure owns.
fn suspend_(c: anytype, e: E, s: *Scope, changes: *Changes, x: *const h.Closure, out: *t.Closure) !void {
    if (out.task.len == 0) return;
    var borrowing = x.*;
    borrowing.by_move = false;
    var inside = out.*;
    if (out.kind != .fn_once) try capture(c, e, s, changes, &borrowing, &inside, null);
    const captures = try c.a.alloc(t.Capture, x.params.len + inside.captures.len);
    const inputs = c.ts.items(c.ts.field(out.signature.sig, .sig, .tys));
    for (captures[0..x.params.len], x.params, inputs[0..x.params.len]) |*cap, p, input| {
        const pat = c.b.pats[@backingInt(p.pat)];
        if (pat != .bind) return error.AsyncParameterPattern;
        cap.* = .{ .local = pat.bind.local, .mode = .by_value, .ty = input.term(), .path = &.{} };
    }
    const Taken = meta.Child(@TypeOf(out.taken));
    const taken = try c.a.alloc(Taken, inside.captures.len);
    out.moved = null;
    for (captures[x.params.len..], taken, inside.captures, 0..) |*cap, *from, own, i| {
        cap.* = own;
        from.* = if (out.kind == .fn_once) .{ .capture = @intCast(i) } else try lent(c, x, out, own);
    }
    const task = try c.a.alloc(t.Closure, if (out.moved == null) 1 else 2);
    @memset(task, out.task[0]);
    task[0].captures = captures;
    if (out.moved) |def| {
        task[1].def = def;
        task[1].captures = try std.mem.concat(c.a, t.Capture, &.{ captures[0..x.params.len], out.captures });
    }
    out.task = task;
    out.taken = taken;
}

/// The way to `place` from the captures of the closure that `out` describes.
fn lent(c: anytype, closure: *const h.Closure, out: *t.Closure, place: t.Capture) !meta.Child(@TypeOf(out.taken)) {
    for (out.captures, 0..) |cap, i| {
        if (cap.local != place.local or cap.path.len > place.path.len) continue;
        if (for (cap.path, place.path[0..cap.path.len]) |x, y| {
            if (meta.activeTag(x) != meta.activeTag(y) or x == .field and x.field.index != y.field.index) break true;
        } else false) continue;
        const rest = place.path[cap.path.len..];
        const by_ref = cap.mode == .by_ref;
        const path = try c.a.alloc(@import("../../types/query.zig").Coroutine.Step, rest.len + @intFromBool(by_ref));
        if (by_ref) path[0] = .deref;
        // What is behind a shared reference outlives the closure.
        var shared = by_ref and cap.mode.by_ref == .shared;
        var at = c.table.shallow(cap.ty);
        if (by_ref) at = c.table.shallow(c.ts.field(at, .ref, .ty));
        for (rest, path[path.len - rest.len ..]) |step, *slot| switch (step) {
            .deref => {
                slot.* = .deref;
                if (c.ts.tag(at) == .ref) {
                    shared = shared or c.ts.field(at, .ref, .mutability) == .not;
                    at = c.table.shallow(c.ts.field(at, .ref, .ty));
                } else at = c.table.shallow(operator.contents(c, at) orelse return error.CapturedPlace);
            },
            .field => |f| {
                if (f.variant != 0) return error.CapturedPlace;
                slot.* = .{ .field = f.index };
                at = c.table.shallow(f.ty);
            },
        };
        if (!shared) out.moved = closure.moved orelse return error.UnknownClosure;
        return .{ .capture = @intCast(i), .path = path };
    }
    return error.CapturedPlace;
}

/// `raw` keeps the lifetimes that the source names; those it leaves out are erased in both. The closure keeps the
/// signature that its place expects: flow equates what is written with it, so no named lifetime meets a bound one.
/// In `bound` each lifetime left out has a place in the closure's binder, so that an alias that names one twice
/// has one: the first `late` places are those of the function around, and `next` is the first free one.
const Said = struct { value: T, raw: T, bound: T };

fn annotation(c: anytype, node: h.TyNode, on: @FieldType(t.Typed.Annotation, "on"), late: usize, next: *u32) !Said {
    const bound_ = try c.lowered(node, next);
    const known = try c.a.alloc(ty.Arg, next.*);
    for (known, 0..) |*arg, i| {
        arg.* = .of(
            .region,
            if (i < late) try c.ts.make(.{ .re_bound = .{ .depth = 0, .index = @intCast(i) } }) else .re_erased,
        );
    }
    const raw = try fold.open(c.ts, bound_, try c.ts.list(known));
    return .{ .value = try c.noted(node, raw, on), .raw = raw, .bound = bound_ };
}

/// The caller can name a block's output with a Future bound. The callable
/// expectations below already put undecided projections in the wait list.
fn futureResult(c: anytype, hint: T) ?T {
    const output = c.q.lang(.future_output) orelse return null;
    const subject = c.table.shallow(hint);
    var it = c.waits.on(c.table.root(subject) orelse return null);
    while (it.next()) |goal| {
        const k = c.ts.get(goal.pred);
        if (k != .is_projection) continue;
        const p = k.is_projection;
        if (p.def != output or p.regions != 0 or p.term.sort != .ty) continue;
        const args = c.ts.items(p.args);
        if (args.len != 1 or c.table.shallow(args[0].term()) != subject) continue;
        return c.table.shallow(p.term.term());
    }
    return null;
}

pub fn infer(c: anytype, e: E, x: *const h.Closure, hint: ?T) anyerror!T {
    const scope = try c.a.create(Scope);
    scope.* = .{ .outer = c.lambda.scope, .changes = .{ .start = c.changes.items.len } };
    if (scope.outer) |outer| try outer.changes.read(c);
    c.lambda.scope = scope;
    defer {
        c.lambda.scope = scope.outer;
        if (scope.outer) |outer| outer.changes.start = c.changes.items.len;
    }
    var regions: u32 = 0;
    var asked: ?ty.ClosureKind = null;
    var named: ty.List = .no_args;
    const expected: []const ty.Arg = if (hint) |v| switch (c.ts.get(c.table.shallow(v))) {
        .fn_ptr => |p| blk: {
            regions = p.regions;
            if (regions != 0) {
                named = c.ts.field(c.ts.field(try fold.eraseFree(c.ts, c.table.shallow(v)), .fn_ptr, .sig), .sig, .tys);
            }
            break :blk c.ts.items(c.ts.field(try fold.erase(c.ts, p.sig), .sig, .tys));
        },
        .infer => try expectations(c, e, x.kind == .async_closure, c.table.shallow(v), &regions, &asked, &named),
        .dynamic => try objectSignature(c, e, c.table.shallow(v), &regions, &named),
        .alias => return error.UnnormalizedClosureExpectation,
        else => &.{},
    } else &.{};
    if (expected.len != 0 and expected.len != x.params.len + 1) return c.fault(e, .call_arity, .err, hint.?);
    const args = try c.a.alloc(ty.Arg, x.params.len + 1);
    // Each lifetime left out of an input that the source writes is any lifetime.
    const quantified = try c.a.alloc(ty.Arg, x.params.len + 1);
    // What the function around the closure binds is one lifetime here. `'static` stands for it until all are erased.
    const around: []ty.Arg = switch (c.q.kind(c.b.owner)) {
        .fn_, .assoc_fn => try c.a.alloc(
            ty.Arg,
            (try @import("../../types/query.zig").outline(c.q, c.b.owner)).regions,
        ),
        else => &.{},
    };
    @memset(around, .of(.region, .re_static));
    const late: u32 = @intCast(around.len);
    var next = late;
    // What the source writes, with the lifetimes that it names. Set once it names one.
    const raw = try c.a.alloc(ty.Arg, x.params.len + 1);
    var outside = false;
    for (x.params, 0..) |p, i| {
        const said: ?Said = if (p.ty.unwrap()) |node| try annotation(c, node, .{ .pat = p.pat }, late, &next) else null;
        const v = if (said) |w| w.value else if (expected.len != 0) expected[i].term() else try c.fresh(.general);
        // `|m: HashMap<_, _>|` leaves the holes to the bound. A failure is reported where the closure is passed.
        if (said != null and expected.len != 0) _ = try eq(&c.table, v, expected[i].term());
        args[i] = .of(.ty, v);
        quantified[i] = if (said) |w| blk: {
            const places = try c.a.alloc(ty.Arg, next);
            for (places, 0..) |*arg, k| {
                arg.* = if (k < late)
                    around[k]
                else
                    .of(.region, try c.ts.make(.{ .re_bound = .{ .depth = 0, .index = @intCast(k - late) } }));
            }
            // An object without a lifetime keeps none here: that is one for all calls, and the body around infers it.
            break :blk .of(.ty, try fold.eraseFree(c.ts, try fold.open(c.ts, w.bound, try c.ts.list(places))));
        } else args[i];
        raw[i] = .of(.ty, if (said) |w| w.raw else v);
        outside = outside or (said != null and c.ts.flags(said.?.raw).has_region);
        try pattern(c, p.pat, v, .move);
    }
    const saved = c.output;
    defer c.output = saved;
    var result_raw: ?T = null;
    c.output = if (x.ret.unwrap()) |node| blk: {
        result_raw = try c.lowered(node, null);
        try c.closure_results.append(c.a, node);
        const said = c.ty_nodes[@backingInt(node)];
        // `fold(0, |n, c| -> usize { n.f() })`: the bound's result is also the type of an input. A failure is reported
        // where the closure is passed.
        if (expected.len != 0) _ = try eq(&c.table, said, expected[x.params.len].term());
        break :blk said;
    } else if (expected.len != 0) expected[x.params.len].term() else try c.fresh(.general);
    const saved_frame = c.suspension;
    defer c.suspension = saved_frame;
    c.suspension = try @import("coroutine.zig").begin(c, x, args);
    const calls_const = comptime @hasField(@TypeOf(c.*), "const_context");
    const saved_const = if (calls_const) c.const_context;
    defer if (calls_const) {
        c.const_context = saved_const;
    };
    if (calls_const) c.const_context = if (x.is_const) .maybe else .not;
    const tracks_success = comptime @hasField(@TypeOf(c.*), "success_body");
    const enclosing = if (tracks_success) c.success_body;
    defer if (tracks_success) {
        c.success_body = enclosing;
    };
    if (tracks_success) c.success_body = if (x.ret != .none or x.kind == .async_block) x.body else null;
    if (tracks_success and
        x.kind == .async_block and
        hint != null and
        @import("../../edition.zig").enabled(.modes, c.b.editionAt(c.b.expr_origins[@backingInt(e)])))
    {
        c.output = futureResult(c, hint.?) orelse c.output;
    }
    _ = try c.expr(x.body, c.output);
    args[x.params.len] = .of(.ty, c.output);
    quantified[x.params.len] = args[x.params.len];
    // Where a bound gives the signature, a lifetime left out is the one that the bound has there.
    const any: u32 = if (expected.len == 0) next - late else 0;
    if (any != 0) named = try c.ts.list(quantified);
    raw[x.params.len] = .of(.ty, result_raw orelse c.output);
    // Only the body around the closure knows the lifetimes that it names.
    if (outside or result_raw != null) try c.annotate(try c.ts.list(raw), .{ .signature = e });
    const sig = try c.ts.make(.{ .sig = .{ .tys = try c.ts.list(args), .flags = .{}, .abi = .empty } });
    var out: t.Closure = .{
        .def = x.def,
        .kind = asked orelse .fn_,
        .signature = .{
            .regions = if (regions != 0) regions else any,
            .sig = sig,
            .constness = if (x.is_const) .const_ else .not,
            .bound = named,
        },
        .captures = &.{},
    };
    // Whether a place moves needs its type, which `v[i] as u32` leaves to a goal.
    try @import("calls.zig").solve(c, false);
    // What a closure uses is read from its patterns and places, which a refused body can lack.
    const refused = c.failures.items.len != 0;
    if (!refused) {
        capture(c, e, scope, &scope.changes, x, &out, if (scope.outer) |outer| &outer.uses else null) catch |err| {
            if (err != error.UnresolvedCapture) return err;
            out.kind = asked orelse .fn_;
            out.known = if (asked == null) .signature else .kind;
            if (scope.outer) |outer| {
                if (scope.reaches(outer)) try outer.uses.append(c.a, .{ .local = undefined, .later = scope });
            }
            try c.lambda.waiting.put(c.a, x.def, c.lambda.open.items.len);
            try c.lambda.open.append(c.a, .{
                .scope = scope,
                .at = e,
                .x = x,
                .index = c.lambda.closures.items.len,
                .asked = asked,
            });
        };
    }
    if (out.known == .all and !refused) try permitted(c, scope, asked, &out);
    const result = try @import("coroutine.zig").resultType(c, x, &out);
    if (out.known == .all and !refused) try suspend_(c, e, scope, &scope.changes, x, &out);
    try c.lambda.index.put(c.a, x.def, c.lambda.closures.items.len);
    try c.lambda.closures.append(c.a, out);
    try out.record(&c.table);
    return result;
}

/// The type of a closure stands for its signature and captures without showing them, so inference finds no circle
/// through it: `g(|_| {})` with `F: FnOnce(Option<F>)`. Whoever reads the body's types goes round without end.
pub fn finite(c: anytype) !void {
    if (c.lambda.closures.items.len == 0) return;
    var w: Circles(@TypeOf(c)) = .{ .c = c };
    defer w.met.deinit(c.a);
    for (c.lambda.closures.items) |*cl| try w.inside(cl);
}

fn Circles(comptime C: type) type {
    return struct {
        const W = @This();
        c: C,
        /// Whether what a type holds is still being walked.
        met: IdMap(T, bool) = .empty,
        /// The closure that the walk is in.
        now: ?struct { cl: *const t.Closure, code: t.Code } = null,

        fn inside(w: *W, cl: *const t.Closure) anyerror!void {
            const around = w.now;
            defer w.now = around;
            w.now = .{ .cl = cl, .code = .closure_in_itself };
            for ([_]T{ cl.signature.sig, cl.resume_ty, cl.yield_ty, cl.return_ty }) |x| _ = try w.visit(x);
            w.now.?.code = .mismatched_types;
            for (cl.captures) |cap| _ = try w.visit(cap.ty);
        }

        pub fn visit(w: *W, x: T) anyerror!T {
            const seen = try w.met.getOrPut(w.c.a, x);
            if (seen.found_existing) {
                if (!seen.value_ptr.*) return x;
                const now = w.now.?;
                for (w.c.b.exprs, 0..) |node, e| {
                    if (node == .closure and node.closure.def == now.cl.def) {
                        return w.c.fault(@fromBackingInt(@as(u32, @intCast(e))), now.code, x, .err);
                    }
                }
                return error.UnknownClosure;
            }
            seen.value_ptr.* = true;
            switch (w.c.ts.get(x)) {
                inline .closure, .coroutine_closure => |of| if (w.c.lambda.index.get(of.def)) |i|
                    try w.inside(&w.c.lambda.closures.items[i]),
                // The future of an async closure has the closure's name.
                .coroutine => |of| if (w.c.lambda.index.get(of.def)) |i| {
                    const cl = &w.c.lambda.closures.items[i];
                    try w.inside(if (cl.task.len != 0) &cl.task[0] else cl);
                },
                else => {},
            }
            _ = try fold.mapChildren(w.c.ts, x, w);
            w.met.getPtr(x).?.* = false;
            return x;
        }
    };
}

/// What the closure's place asked for decides its kind, so the use that needs more is wrong, not the closure.
fn permitted(c: anytype, s: *const Scope, asked: ?ty.ClosureKind, out: *const t.Closure) !void {
    if (@backingInt(out.kind) <= @backingInt(asked orelse return)) return;
    const use = s.exceeds orelse return error.UnresolvedCapture;
    return c.fault(use.at, use.code, c.expr_ty[@backingInt(use.at)], .err);
}

/// Whether the use writes to the place `last` by an assignment that no impl defines.
fn assigns(c: anytype, use: Use, last: E) bool {
    const parent = use.parent orelse return false;
    return switch (c.b.exprs[@backingInt(parent)]) {
        .assign => |op| op.lhs == last,
        .assign_op => |op| op.lhs == last and c.resolution[@backingInt(parent)] != .item,
        else => false,
    };
}

/// A call of a closure whose kind is not known yet.
pub fn calledLater(c: anytype, d: ids.Def, at: E, callee: E, v: T) !void {
    const i = c.lambda.waiting.get(d) orelse return error.UnknownClosure;
    try c.lambda.open.items[i].calls.append(c.a, .{ .at = at, .callee = callee, .ty = v });
}

/// Decides what the closures left open capture. Every type that the body names is known now.
pub fn close(c: anytype) anyerror!void {
    const s = &c.lambda;
    if (s.open.items.len == 0) return;
    s.ended = true;
    var changes: Changes = .{ .start = 0 };
    for (s.open.items) |*o| {
        var out = s.closures.items[o.index];
        try capture(c, o.at, o.scope, &changes, o.x, &out, &o.scope.given);
        try permitted(c, o.scope, o.asked, &out);
        out.known = .all;
        try suspend_(c, o.at, o.scope, &changes, o.x, &out);
        s.closures.items[o.index] = out;
        try out.record(&c.table);
        for (o.calls.items) |call| {
            if (out.kind == .fn_once) continue;
            try @import("calls.zig").borrowCallee(
                c,
                call.at,
                call.callee,
                call.ty,
                if (out.kind == .fn_mut) .mut else .not,
            );
            // `fs[0]()` makes a borrow below the callee mutable, which was read before.
            if (out.kind == .fn_mut) changes = .{ .start = 0 };
        }
    }
    s.open.clearRetainingCapacity();
    s.waiting.clearRetainingCapacity();
    c.waits.closed = true;
}

const eq = @import("../../types/relate.zig").eq;
/// With `is_async`, `output` is what the future gives that a call returns.
const Bound = struct { self: T, input: T, output: ?T, kind: ty.ClosureKind, is_async: bool };

// A call can instantiate a quantified environment predicate. Proving a
// quantified obligation still requires the solver's rigid placeholders.
pub fn useBound(c: anytype, pred: T) !?Bound {
    if (bound(c, pred)) |b| return b;
    const n = switch (c.ts.get(pred)) {
        inline .is_trait, .is_projection => |p| p.regions,
        else => return null,
    };
    if (n == 0) return null;
    const inst = try solve.instantiate(c, pred, false);
    return bound(c, try fold.eraseFree(c.ts, inst));
}

fn bound(c: anytype, pred: T) ?Bound {
    if (comptime !@hasDecl(@TypeOf(c.q.*), "lang")) return null;
    var output: ?T = null;
    var kind: ty.ClosureKind = .fn_once;
    var is_async = false;
    const args = c.ts.items(switch (c.ts.get(pred)) {
        .is_trait => |g| blk: {
            if (g.regions != 0 or g.polarity != .positive) return null;
            switch (c.q.langOf(g.trait) orelse return null) {
                .@"fn" => kind = .fn_,
                .fn_mut => kind = .fn_mut,
                .fn_once => {},
                .async_fn => {
                    kind = .fn_;
                    is_async = true;
                },
                .async_fn_mut => {
                    kind = .fn_mut;
                    is_async = true;
                },
                .async_fn_once => is_async = true,
                else => return null,
            }
            break :blk g.args;
        },
        .is_projection => |g| blk: {
            if (g.regions != 0) return null;
            if (g.def == c.q.lang(.async_fn_once_output)) {
                is_async = true;
            } else if (g.def != c.q.lang(.fn_once_output)) {
                return null;
            }
            output = g.term.term();
            break :blk g.args;
        },
        else => return null,
    });
    if (args.len != 2) return null;
    return .{
        .self = c.table.shallow(args[0].term()),
        .input = c.table.shallow(args[1].term()),
        .output = output,
        .kind = kind,
        .is_async = is_async,
    };
}

const Result = solve.Result;
const solve = @import("../../types/solve/root.zig");
const bounds = @import("../../types/solve/bounds.zig");

pub fn prove(c: anytype, s: anytype, pred: T) anyerror!?Result {
    if (comptime !@hasField(@TypeOf(c.*), "lambda")) return null;
    const quantified = switch (c.ts.get(pred)) {
        inline .is_trait, .is_projection => |p| blk: {
            // The solver decides whether a closure is const.
            if (comptime @hasField(@TypeOf(p), "constness")) if (p.constness != .not) return null;
            const args = c.ts.items(p.args);
            if (args.len != 2 or c.ts.tag(c.table.shallow(args[0].term())) != .closure) return null;
            break :blk p.regions != 0;
        },
        else => return null,
    };
    // An undecided goal must leave no bindings: they would wake it again, forever.
    const before = c.table.snapshot();
    const r = attempt(c, s, pred, quantified) catch |err| {
        c.table.rollback(before);
        return err;
    };
    if (r != null and r.?.status == .yes) c.table.commit(before) else c.table.rollback(before);
    return r;
}

fn attempt(c: anytype, s: anytype, pred: T, quantified: bool) anyerror!?Result {
    var b = try useBound(c, pred) orelse return null;
    if (b.is_async) return null;
    const cl = try c.lambda.get(c.ts.field(b.self, .closure, .def));
    if (@backingInt(cl.kind) > @backingInt(b.kind)) return solve.no(pred);
    const sig = c.ts.items(c.ts.field(cl.signature.sig, .sig, .tys));
    var input = try c.ts.make(.{ .tuple = .{ .elems = try c.ts.list(sig[0 .. sig.len - 1]) } });
    // Regions are erased here, so generality is a fact of the closure.
    if (quantified and cl.signature.regions == 0 and try erasedRegions(c.ts, input) != 0) return solve.no(pred);
    const args = try s.normalize(&b.input);
    if (args.status != .yes) return args;
    // A variable of the closure's signature can stand for a type that names a projection, as the goal can.
    const own = try s.normalize(&input);
    if (own.status != .yes) return own;
    if (!try eq(&c.table, b.input, input)) return solve.no(pred);
    if (b.output) |*v| {
        const out = try s.normalize(v);
        if (out.status != .yes) return out;
        var result = sig[sig.len - 1].term();
        const made = try s.normalize(&result);
        if (made.status != .yes) return made;
        if (!try eq(&c.table, v.*, result)) return solve.no(pred);
    }
    return if (cl.known == .signature and b.kind != .fn_once) solve.ambiguous else solve.yes;
}

/// Counts the lifetimes that a type leaves out. Those in an object or a function pointer belong to that type.
const Elided = struct {
    ts: ty.Types,
    n: u32 = 0,

    pub fn visit(w: *Elided, x: T) anyerror!T {
        switch (w.ts.get(x)) {
            .prim, .infer, .param, .fn_ptr, .dynamic, .err => {},
            .re_erased => w.n += 1,
            else => return fold.mapChildren(w.ts, x, w),
        }
        return x;
    }
};

pub fn erasedRegions(ts: ty.Types, v: T) !u32 {
    var w: Elided = .{ .ts = ts };
    _ = try w.visit(v);
    return w.n;
}

/// What a bound says about calls, itself or through its supertraits: `trait Filter: Fn(&str) -> bool`.
const Callable = struct {
    list: ArrayList(T) = .empty,
    next: usize = 0,
    seen: IdMap(T, void) = .empty,

    fn start(w: *Callable, c: anytype, pred: T) !void {
        w.list.clearRetainingCapacity();
        w.seen.clearRetainingCapacity();
        w.next = 0;
        try w.list.append(c.a, pred);
    }

    fn deinit(w: *Callable, a: std.mem.Allocator) void {
        w.list.deinit(a);
        w.seen.deinit(a);
    }

    fn callable(c: anytype, pred: T) bool {
        return switch (c.ts.get(pred)) {
            .is_trait => |p| switch (c.q.langOf(p.trait) orelse return false) {
                .@"fn", .fn_mut, .fn_once, .async_fn, .async_fn_mut, .async_fn_once => true,
                else => false,
            },
            .is_projection => |p| p.def == c.q.lang(.fn_once_output) or p.def == c.q.lang(.async_fn_once_output),
            else => false,
        };
    }

    fn step(w: *Callable, c: anytype) !?T {
        while (w.next < w.list.items.len) {
            const pred = w.list.items[w.next];
            w.next += 1;
            if (callable(c, pred)) return pred;
            if (comptime !@hasDecl(@TypeOf(c.q.*), "superPredicates")) continue;
            const k = c.ts.get(pred);
            if (k != .is_trait or k.is_trait.polarity != .positive) continue;
            if ((try w.seen.getOrPut(c.a, pred)).found_existing) continue;
            if (w.seen.count() == bounds.long and try bounds.endless(c.a, c.ts, c.q, w.list.items[0..1])) {
                return error.BoundOverflow;
            }
            for (try c.q.superPredicates(k.is_trait.trait)) |sup| switch (c.ts.tag(sup)) {
                .is_trait, .is_projection => try w.list.append(
                    c.a,
                    try fold.eraseFree(c.ts, try bounds.implied(c.ts, k.is_trait, sup)),
                ),
                else => {},
            };
        }
        return null;
    }
};

// The object supplies an expectation without turning a borrowing closure into a function pointer.
fn objectSignature(c: anytype, e: E, object: T, regions: *u32, named: *ty.List) ![]const ty.Arg {
    const output = c.q.lang(.fn_once_output) orelse return &.{};
    const obj = c.ts.get(object).dynamic;
    var walk: Callable = .{};
    defer walk.deinit(c.a);
    for (c.ts.items(obj.preds)) |arg| {
        if (c.ts.tag(arg.term()) == .exists_auto) continue;
        try walk.start(c, try bounds.existential(c, object, arg.term(), obj.regions));
        while (try walk.step(c)) |pred| {
            if (c.ts.tag(pred) != .is_projection) continue;
            const p = c.ts.get(pred).is_projection;
            if (p.def != output) continue;
            const erased = try c.a.alloc(ty.Arg, p.regions);
            @memset(erased, .of(.region, .re_erased));
            const said = try c.ts.list(erased);
            const args = c.ts.items(try fold.open(c.ts, p.args, said));
            if (args.len != 2 or c.ts.tag(args[1].term()) != .tuple or p.term.sort != .ty) {
                return error.CallableObjectSignature;
            }
            const inputs = c.ts.items(c.ts.field(args[1].term(), .tuple, .elems));
            const values = try c.a.alloc(ty.Arg, inputs.len + 1);
            @memcpy(values[0..inputs.len], inputs);
            values[inputs.len] = .of(.ty, try fold.open(c.ts, p.term.term(), said));
            for (values) |*v| {
                if (c.ts.flags(v.term()).has_alias) {
                    v.* = .of(.ty, try @import("calls.zig").deferProjections(c, e, v.term()));
                }
            }
            regions.* = p.regions;
            if (p.regions != 0) named.* = try bySelf(c, pred);
            return values;
        }
    }
    return &.{};
}

/// The inputs and the result that a projection of a callable's output gives, under its binder.
fn bySelf(c: anytype, pred: T) !ty.List {
    const args, const output = switch (c.ts.get(pred)) {
        .is_projection => |p| .{ c.ts.items(p.args), p.term },
        else => return .no_args,
    };
    const tuple = c.ts.get(c.table.shallow(args[args.len - 1].term()));
    if (tuple != .tuple) return .no_args;
    const inputs = c.ts.items(tuple.tuple.elems);
    const all = try c.a.alloc(ty.Arg, inputs.len + 1);
    @memcpy(all[0..inputs.len], inputs);
    all[inputs.len] = output;
    return fold.eraseFree(c.ts, try c.ts.list(all));
}

/// `kind`: what the bounds ask at most. `F: FnOnce()` makes a closure that one call uses up,
/// whatever its body does.
fn expectations(
    c: anytype,
    e: E,
    is_async: bool,
    self: T,
    regions: *u32,
    kind: *?ty.ClosureKind,
    named: *ty.List,
) ![]const ty.Arg {
    var found: ?Bound = null;
    var asked: ?ty.ClosureKind = null;
    const calls = @import("calls.zig");
    try calls.solve(c, false);
    var it = c.waits.on(c.table.root(self) orelse return &.{});
    var walk: Callable = .{};
    defer walk.deinit(c.a);
    while (it.next()) |goal| {
        try walk.start(c, goal.pred);
        while (try walk.step(c)) |pred| {
            var b = try useBound(c, pred) orelse continue;
            // As in rustc, `AsyncFn` says nothing of a plain closure. `Fn() -> F` says what an async one returns, not
            // what its body gives.
            if (b.is_async and !is_async) continue;
            if (b.is_async != is_async) b.output = null;
            if (self != b.self) continue;
            // `F: FnOnce<A>` asks for its kind before it knows `A`.
            if (c.ts.tag(pred) == .is_trait and (asked == null or @backingInt(b.kind) < @backingInt(asked.?))) {
                asked = b.kind;
            }
            if (c.ts.tag(b.input) != .tuple) continue;
            if (found != null and found.?.output != null) continue;
            found = b;
            named.* = if (b.output != null) try bySelf(c, pred) else .no_args;
            regions.* = @max(regions.*, switch (c.ts.get(pred)) {
                inline .is_trait, .is_projection => |p| p.regions,
                else => unreachable,
            });
        }
    }
    kind.* = asked;
    const b = found orelse return &.{};
    // The body needs the type behind `I::Item`, not the projection.
    const wanted = c.pending.items.len;
    const tuple = try calls.deferProjections(c, e, b.input);
    const output = if (b.output) |o| try calls.deferProjections(c, e, o) else try c.fresh(.general);
    if (c.pending.items.len != wanted) try calls.solve(c, false);
    const input = c.ts.items(c.ts.field(tuple, .tuple, .elems));
    const values = try c.a.alloc(ty.Arg, input.len + 1);
    for (values[0..input.len], input) |*v, arg| v.* = .of(.ty, try c.table.resolve(arg.term()));
    values[input.len] = .of(.ty, output);
    return values;
}

pub fn copied(c: anytype, raw: T) anyerror!bool {
    const value = c.table.shallow(raw);
    switch (c.ts.get(value)) {
        .prim => |p| return p != .str,
        .infer => |v| return if (v.kind != .general) true else if (c.lambda.ended) false else error.UnresolvedCapture,
        .ref => |r| return r.mutability == .not,
        .ptr, .fn_ptr, .fn_def => return true,
        .tuple => |tup| {
            for (c.ts.items(tup.elems)) |elem| if (!try copied(c, elem.term())) return false;
            return true;
        },
        .array => |arr| return copied(c, arr.elem),
        .closure => |cl| {
            if (c.lambda.copy_status.get(cl.def)) |status| return switch (status) {
                .active => error.CyclicClosure,
                .yes => true,
                .no => false,
            };
            if (c.lambda.closures.items[c.lambda.index.get(cl.def) orelse return error.UnknownClosure].known != .all) {
                return error.UnresolvedCapture;
            }
            try c.lambda.copy_status.put(c.a, cl.def, .active);
            errdefer _ = c.lambda.copy_status.remove(cl.def);
            const ok = for ((try c.lambda.get(cl.def)).captures) |cap| {
                switch (cap.mode) {
                    .by_ref => |m| if (m != .shared) break false,
                    .by_value => if (!try copied(c, cap.ty)) break false,
                }
            } else true;
            try c.lambda.copy_status.put(c.a, cl.def, if (ok) .yes else .no);
            return ok;
        },
        else => {},
    }
    if (comptime !@hasDecl(@TypeOf(c.q.*), "implsOf")) return error.CaptureCopyFacts;
    const solver = solve;
    if (comptime @hasField(@TypeOf(c.q.*), "db")) if (!c.q.db.indexed) return error.MissingImplIndex;
    const tr = c.q.lang(.copy) orelse return error.CaptureCopyFacts;
    const args = try c.ts.list(&.{.of(.ty, value)});
    const goal = try c.ts.traitGoal(tr, args);
    const snap = c.table.snapshot();
    defer c.table.rollback(snap);
    var slv = solver.Solver(@TypeOf(c.q)).init(c.q, &c.table, c.cache, try @import("calls.zig").environment(c));
    return switch ((try slv.prove(goal)).status) {
        .yes => true,
        .no => false,
        .ambiguous => if (c.lambda.ended and (try c.table.resolve(value)).isLocal()) false else error.UnresolvedCapture,
        .overflow => c.endless(.endless_goal, goal),
    };
}

const Mode = enum(u8) { shared, unique, mutable, value };
const Prefix = struct { local: h.Local, parent: ?usize, field: ?u32 };
const Place = struct { key: Prefix, ty: T, direct: bool = false, mode: Mode = .shared, shared_deref: ?usize = null };

fn ends(c: anytype, raw: T) !bool {
    if (comptime !@hasDecl(@TypeOf(c.q.*), "implsOf")) return false;
    const v = c.ts.get(c.table.shallow(raw));
    if (v != .adt) return false;
    var impls = c.q.implsOf(c.table.home, c.q.lang(.drop) orelse return false, .{ .def = v.adt.def });
    return impls.next() != null;
}

const Places = struct {
    index: IdMap(Prefix, usize) = .empty,
    nodes: ArrayList(Place) = .empty,

    fn intern(p: *Places, a: std.mem.Allocator, key: Prefix, v: T) !usize {
        const entry = try p.index.getOrPut(a, key);
        if (!entry.found_existing) {
            entry.value_ptr.* = p.nodes.items.len;
            try p.nodes.append(a, .{ .key = key, .ty = v });
        }
        return entry.value_ptr.*;
    }

    fn record(p: *Places, c: anytype, id: usize, out: *t.Closure, access: Mode, by_move: bool) anyerror!void {
        if (access == .value) out.kind = .fn_once else if (access != .shared and out.kind == .fn_) out.kind = .fn_mut;
        const mode = if (by_move) Mode.value else access;
        var at = id;
        // Nothing moves out through a pointer: the pointer moves in whole.
        if (mode == .value) {
            var i = id;
            while (p.nodes.items[i].key.parent) |parent| : (i = parent) {
                if (p.nodes.items[i].key.field == null) {
                    at = parent;
                }
            }
            // Nor out of a value with a destructor: that moves in whole.
            const taken = p.nodes.items[at].ty;
            var whole: ?usize = null;
            i = at;
            while (p.nodes.items[i].key.parent) |parent| : (i = parent) {
                if (try ends(c, p.nodes.items[parent].ty)) {
                    whole = parent;
                }
            }
            if (whole) |parent| {
                if (!try copied(c, taken)) {
                    at = parent;
                }
            }
        }
        const node = &p.nodes.items[at];
        node.direct = true;
        if (@backingInt(mode) > @backingInt(node.mode)) node.mode = mode;
    }

    fn field(
        p: *Places,
        c: anytype,
        base: usize,
        child: h.Pat,
        index: u32,
        precise: bool,
        indirect: bool,
        by_move: bool,
        out: *t.Closure,
    ) anyerror!void {
        const i = @backingInt(child);
        if (c.b.pats[i] == .wild or c.b.pats[i] == .rest) return;
        const value = if (c.pat_derefs[i].len != 0) c.pat_derefs[i][0] else c.pat_ty[i];
        const id = if (precise)
            try p.intern(c.a, .{ .local = p.nodes.items[base].key.local, .parent = base, .field = index }, value)
        else
            base;
        try p.destructure(c, id, child, precise, indirect, by_move, out);
    }

    fn update(
        p: *Places,
        c: anytype,
        base: usize,
        r: @FieldType(h.Node, "struct_"),
        whole: T,
        precise: bool,
        by_move: bool,
        out: *t.Closure,
    ) anyerror!void {
        const k = c.ts.get(whole);
        if (k != .adt) return error.CaptureUpdateType;
        const adt = try c.q.adt(k.adt.def);
        const variant = adt.variants[0];
        const named = try c.a.alloc(bool, variant.fields.len);
        @memset(named, false);
        for (c.b.list(r.fields)) |f|
            named[
                try @import("mod.zig").fieldIndex(c, variant.def, variant.fields, f.name) orelse
                    return error.UnknownPatternField
            ] = true;
        const split = precise and adt.repr.pack == null;
        for (variant.fields, named, 0..) |f, skip, i| {
            if (skip) continue;
            const value = c.table.shallow(try @import("mod.zig").fieldType(c, f, k.adt.args));
            const id = if (split)
                try p.intern(
                    c.a,
                    .{ .local = p.nodes.items[base].key.local, .parent = base, .field = @intCast(i) },
                    value,
                )
            else
                base;
            try p.record(c, id, out, if (try copied(c, value)) .shared else .value, by_move);
        }
    }

    // Pattern checking has already aligned rests and chosen binding modes.
    // A wildcard never consumes the field, even in a move closure.
    fn destructure(
        p: *Places,
        c: anytype,
        start: usize,
        pat: h.Pat,
        split: bool,
        through_ref: bool,
        by_move: bool,
        out: *t.Closure,
    ) anyerror!void {
        const i = @backingInt(pat);
        const node = c.b.pats[i];
        var precise = split;
        var indirect = through_ref;
        var id = start;
        const local = p.nodes.items[id].key.local;
        for (c.pat_derefs[i]) |ref| {
            if (c.ts.tag(ref) == .adt) {
                // Which member the union holds is read from the whole value.
                try p.record(c, id, out, .shared, by_move);
                precise = false;
            } else if (precise and !by_move) {
                id = try p.intern(c.a, .{ .local = local, .parent = id, .field = null }, c.ts.field(ref, .ref, .ty));
            } else {
                precise = false;
                indirect = true;
            }
        }
        const value = c.table.shallow(c.pat_ty[i]);
        switch (node) {
            .wild, .rest => {},
            .bind => |b| {
                const mode: Mode = switch (c.pat_mode[i]) {
                    .move => if (try copied(c, value)) .shared else .value,
                    .ref => |m| if (m == .not) .shared else if (indirect) .unique else .mutable,
                };
                try p.record(c, id, out, mode, by_move);
                if (b.sub.unwrap()) |child| try p.destructure(c, id, child, precise, indirect, by_move, out);
            },
            .ref => |r| {
                const follow = precise and !by_move;
                if (follow) {
                    id = try p.intern(
                        c.a,
                        .{ .local = local, .parent = id, .field = null },
                        c.ts.field(value, .ref, .ty),
                    );
                }
                try p.destructure(c, id, r.pat, follow, indirect or !follow, by_move, out);
            },
            .tuple, .tuple_struct, .struct_ => {
                var count: usize = 0;
                if (node == .tuple) {
                    if (c.ts.tag(value) != .tuple) return error.CaptureTupleType;
                    count = c.ts.items(c.ts.field(value, .tuple, .elems)).len;
                } else {
                    const adt = try c.q.adt(c.ts.field(value, .adt, .def));
                    precise = precise and adt.kind == .struct_ and adt.repr.pack == null;
                    if (adt.kind == .enum_) try p.record(c, id, out, .shared, by_move);
                    const variant = adt.variants[c.pat_resolution[i].variant];
                    count = variant.fields.len;
                    if (node == .struct_) {
                        for (c.b.list(node.struct_.fields)) |f| {
                            const index = try @import("mod.zig").fieldIndex(
                                c,
                                variant.def,
                                variant.fields,
                                f.name,
                            ) orelse return error.UnknownPatternField;
                            try p.field(c, id, f.pat, index, precise, indirect, by_move, out);
                        }
                        return;
                    }
                }
                const children = c.b.list(if (node == .tuple) node.tuple else node.tuple_struct.elems);
                var index: usize = 0;
                for (children) |child| {
                    if (c.b.pats[@backingInt(child)] == .rest) {
                        index += count + 1 - children.len;
                        continue;
                    }
                    try p.field(c, id, child, @intCast(index), precise, indirect, by_move, out);
                    index += 1;
                }
            },
            .or_ => |children| for (c.b.list(children)) |child|
                try p.destructure(c, id, child, precise, indirect, by_move, out),
            .slice => |children| {
                try p.record(c, id, out, .shared, by_move);
                for (c.b.list(children)) |child| try p.destructure(c, id, child, false, indirect, by_move, out);
            },
            .value, .path, .range, .never => try p.record(c, id, out, .shared, by_move),
            .guard => |g| try p.destructure(c, id, g.pat, precise, indirect, by_move, out),
            .box, .deref, .err => return error.CapturePattern,
        }
    }

    fn emit(p: *Places, c: anytype, outer: ?*Scope, to: ?*ArrayList(Use)) ![]const t.Capture {
        // Capturing beyond a shared dereference can tie the environment to
        // the shorter lifetime of a field borrow. Keep the rightmost such
        // dereference and merge siblings before propagating capture modes.
        for (p.nodes.items, 0..) |*node, i| {
            const parent = p.nodes.items[node.key.parent orelse continue];
            const base = c.ts.get(c.table.shallow(parent.ty));
            node.shared_deref = if (node.key.field == null and base == .ref and base.ref.mutability == .not)
                i
            else
                parent.shared_deref;
            if (node.direct and node.mode == .shared) {
                if (node.shared_deref) |target| {
                    if (target != i) {
                        p.nodes.items[target].direct = true;
                        node.direct = false;
                    }
                }
            }
        }
        // Parents precede children. Strengthen overlapping captures bottom-up,
        // then suppress every descendant of a directly captured prefix.
        var n = p.nodes.items.len;
        while (n > 0) {
            n -= 1;
            const child = p.nodes.items[n];
            const parent = &(p.nodes.items[child.key.parent orelse continue]);
            const mode: Mode = if (child.key.field == null and child.mode == .mutable) .unique else child.mode;
            if (@backingInt(mode) > @backingInt(parent.mode)) parent.mode = mode;
        }
        var captures: ArrayList(t.Capture) = .empty;
        // Surviving paths share prefixes, so reserve an upper bound before storing slices.
        var count: usize = 0;
        for (p.nodes.items) |node| {
            if (!node.direct) continue;
            var key = node.key;
            while (key.parent) |i| : (key = p.nodes.items[i].key) {
                if (p.nodes.items[i].direct) break;
                count += 1;
            }
        }
        var steps = try ArrayList(Step).initCapacity(c.a, count);
        for (p.nodes.items, 0..) |*node, id| {
            if (node.key.parent) |i| {
                if (p.nodes.items[i].direct) {
                    node.direct = true;
                    continue;
                }
            }
            if (!node.direct) continue;
            if (outer) |s| {
                if (!s.locals.contains(node.key.local)) {
                    try to.?.append(c.a, .{ .local = node.key.local, .nested = .{ .nodes = p.nodes.items, .id = id } });
                }
            }
            const start = steps.items.len;
            var key = node.key;
            while (key.parent) |i| : (key = p.nodes.items[i].key)
                steps.appendAssumeCapacity(if (key.field) |idx|
                    .{ .field = .{ .index = idx, .variant = 0, .ty = p.nodes.items[p.index.get(key).?].ty } }
                else
                    .deref);
            std.mem.reverse(Step, steps.items[start..]);
            const mode: t.CaptureMode = switch (node.mode) {
                .value => .by_value,
                .mutable => .{ .by_ref = .mutable },
                .shared => .{ .by_ref = .shared },
                .unique => .{ .by_ref = .unique_immutable },
            };
            const captured = if (node.mode == .value)
                node.ty
            else
                try reference(c.ts, node.ty, if (node.mode == .shared) .not else .mut);
            try captures.append(c.a, .{
                .local = key.local,
                .path = steps.items[start..],
                .mode = mode,
                .ty = captured,
            });
        }
        return captures.items;
    }
};
