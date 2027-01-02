//! Scratch and results share a body arena. Only the interners survive its reset.
const std = @import("std");
const nesting = @import("../../nesting.zig");
const IdMap = @import("../../map.zig").Map;
const ids = @import("../../ids.zig");
const types = @import("../../types/mod.zig");
const holes = @import("../../types/holes.zig");
const outlives = @import("../../types/outlives.zig");
const ty = @import("../../types/ty.zig");
const h = @import("../hir.zig");
const t = @import("../typed.zig");
const calls = @import("calls.zig");
const ops = @import("ops.zig");
const Join = @import("join.zig").Join;
const pattern = @import("pattern.zig").pattern;
const scrutinee = @import("pattern.zig").scrutinee;
const comptime_check = @import("comptime.zig");
const Leaving = @import("leaving.zig").Leaving;
const A = std.mem.Allocator;
const T = ty.Term;
const E = h.Expr;
const Choices = @import("../lower/mod.zig").Choices;
const ArrayList = std.ArrayList;
const AutoHashMapUnmanaged = std.AutoHashMapUnmanaged;

fn fill(a: A, comptime V: type, n: usize, value: V) ![]V {
    const col = try a.alloc(V, n);
    @memset(col, value);
    return col;
}

pub fn check(a: A, ts: ty.Types, q: anytype, b: *const h.Body) !t.Typed {
    var cache: types.solve.Cache = .{};
    return checkCached(a, ts, q, b, &cache);
}

/// Share only while the database and global type interner remain unchanged.
pub fn checkCached(a: A, ts: ty.Types, q: anytype, b: *const h.Body, cache: *types.solve.Cache) !t.Typed {
    return checkWithChoices(a, ts, q, b, cache, null);
}

pub fn checkWithChoices(
    a: A,
    ts: ty.Types,
    q: anytype,
    b: *const h.Body,
    cache: *types.solve.Cache,
    choices: ?*Choices,
) !t.Typed {
    var c = try initContext(a, ts, q, b, cache);
    c.choices = choices;
    c.run() catch |err| {
        if (!c.tolerates(err)) return err;
    };
    if (c.failures.items.len != 0) return rejected(c.failures.items);
    return columns(&c);
}

pub const Left = union(enum) { errors: []const T, faults: []const t.Fault };

/// The errors that leave the body of a function, or what is wrong with it.
pub fn leaving(a: A, ts: ty.Types, q: anytype, b: *const h.Body, cache: *types.solve.Cache, choices: *Choices) !Left {
    var c = try initContext(a, ts, q, b, cache);
    c.choices = choices;
    var found: Leaving = .{};
    c.leaving = &found;
    const errors: []const T = if (c.run()) |_| found.types(&c) catch |err| blk: {
        if (!c.tolerates(err)) return err;
        break :blk &.{};
    } else |err| blk: {
        if (!c.tolerates(err)) return err;
        break :blk &.{};
    };
    return if (c.failures.items.len != 0) .{ .faults = c.failures.items } else .{ .errors = errors };
}

fn initContext(a: A, ts: ty.Types, q: anytype, b: *const h.Body, cache: *types.solve.Cache) !Context(@TypeOf(q)) {
    const n = b.exprs.len;
    const m = b.pats.len;
    var table: types.infer.Table = .init(a, ts, b.owner.owner());
    table.erased = true;
    const failures = try a.create(ArrayList(t.Fault));
    failures.* = .empty;
    return .{
        .a = a,
        .ts = ts,
        .q = q,
        .b = b,
        .table = table,
        .cache = cache,
        .failures = failures,
        .expr_ty = try fill(a, T, n, .err),
        .pat_ty = try fill(a, T, m, .err),
        .local_ty = try fill(a, T, b.locals.len, .err),
        .ty_nodes = try fill(a, T, b.ty_nodes.len, .err),
        .resolution = try fill(a, t.Resolution, n, .builtin),
        .pat_resolution = try fill(a, t.Resolution, m, .builtin),
        .label_indices = try fill(a, u32, b.field_inits.len + b.field_pats.len, std.math.maxInt(u32)),
        .pat_mode = try fill(a, t.BindingMode, m, .move),
        .pat_derefs = try fill(a, []const T, m, &.{}),
        .adjust_at = try fill(a, u32, n + 1, 0),
        .spans = try fill(a, Span, n, .{}),
    };
}

/// The changes that checking an expression, with all below it, recorded.
const Span = struct { from: usize = 0, to: usize = 0 };

fn columns(c: anytype) anyerror!t.Typed {
    const a = c.a;
    const b = c.b;
    const n = b.exprs.len;
    const adjustments = try a.alloc(t.Adjust, c.changes.items.len);
    for (1..n + 1) |i| c.adjust_at[i] += c.adjust_at[i - 1];
    var k = c.changes.items.len;
    while (k > 0) {
        k -= 1;
        const change = c.changes.items[k];
        const j = @backingInt(change.expr) + 1;
        c.adjust_at[j] -= 1;
        adjustments[c.adjust_at[j]] = change.adjustment;
    }
    @memmove(c.adjust_at[0..n], c.adjust_at[1..]);
    c.adjust_at[n] = @intCast(adjustments.len);
    // A call's arguments are checked before the call around it.
    std.mem.sort(t.Given, c.given.items, {}, struct {
        fn less(_: void, x: t.Given, y: t.Given) bool {
            return @backingInt(x.call) < @backingInt(y.call);
        }
    }.less);
    var result: t.Typed = .{
        .expr_ty = c.expr_ty,
        .pat_ty = c.pat_ty,
        .ty_nodes = c.ty_nodes,
        .local_ty = c.local_ty,
        .resolution = c.resolution,
        .offsets = c.offsets.items,
        .pat_resolution = c.pat_resolution,
        .label_indices = c.label_indices,
        .pat_mode = c.pat_mode,
        .pat_derefs = c.pat_derefs,
        .adjust_at = c.adjust_at,
        .adjusts = adjustments,
        .given = c.given.items,
        .annotations = c.annotations.items,
        .closures = c.lambda.closures.items,
        .opaque_defs = c.hidden.items,
        .member_goals = c.member_goals.items,
        .faults = &.{},
    };
    if (try @import("../passes/mod.zig").checked(c, &result)) |f| {
        var found = f;
        found.body = b.owner;
        return rejected(try a.dupe(t.Fault, &.{found}));
    }
    // The passes prove goals of their own, which may owe too.
    result.outlives = try calls.owed(c);
    return result;
}

fn rejected(faults: []const t.Fault) t.Typed {
    return .{
        .expr_ty = &.{},
        .pat_ty = &.{},
        .local_ty = &.{},
        .ty_nodes = &.{},
        .resolution = &.{},
        .pat_resolution = &.{},
        .pat_mode = &.{},
        .pat_derefs = &.{},
        .adjust_at = &.{0},
        .adjusts = &.{},
        .annotations = &.{},
        .closures = &.{},
        .faults = faults,
    };
}

pub fn Context(comptime Q: type) type {
    return struct {
        const C = @This();
        indexed: IdMap(ids.Def, void) = .empty,
        field_index: FieldMap = .empty,
        a: A,
        ts: ty.Types,
        q: Q,
        b: *const h.Body,
        choices: ?*Choices = null,
        argument_of: ?E = null,
        table: types.infer.Table,
        cache: *types.solve.Cache,
        env: ?T = null,
        /// Traits in scope, by the list that names give the function or a block.
        scope: IdMap([*]const ids.Def, IdMap(ids.Def, void)) = .empty,
        method_goals: IdMap(T, bool) = .empty,
        /// The traits that the bounds in `env` give a parameter or an object, supertraits included.
        bound_traits: IdMap(struct { env: T, base: T }, []const ids.Def) = .empty,
        method_names: IdMap(struct { scope: ?[*]const ids.Def, name: ids.Symbol }, []const ids.Def) = .empty,
        expr_ty: []T,
        pat_ty: []T,
        local_ty: []T,
        ty_nodes: []T,
        resolution: []t.Resolution,
        pat_resolution: []t.Resolution,
        label_indices: []u32,
        pat_mode: []t.BindingMode,
        pat_derefs: [][]const T,
        adjust_at: []u32,
        offsets: ArrayList(t.Offset) = .empty,
        changes: ArrayList(struct { expr: E, adjustment: t.Adjust }) = .empty,
        spans: []Span,
        annotations: ArrayList(t.Typed.Annotation) = .empty,
        closure_results: ArrayList(h.TyNode) = .empty,
        /// Written types whose value in `ty_nodes` no longer names their aliases, which have bounds of their own.
        aliased: ArrayList(struct { node: h.TyNode, ty: T }) = .empty,
        /// Goals since the last `calls.solve`; undecided ones move to `waits`.
        pending: ArrayList(calls.Goal) = .empty,
        waits: calls.Waits = .{},
        operators: ArrayList(@import("operator.zig").Use) = .empty,
        defaults: ArrayList(T) = .empty,
        diverging: ArrayList(T) = .empty,
        /// Casts such as `f as _`, whose kind waits for a type that a later use gives.
        late_casts: ArrayList(LateCast) = .empty,
        keeps: ArrayList(E) = .empty,
        /// The `let PAT;` that says neither type nor value.
        bare_lets: ArrayList(struct { pat: h.Pat, ty: T }) = .empty,
        loops: ArrayList(struct { label: E, ty: T, used: bool = false }) = .empty,
        /// What is wrong with the body, in the order found. Inline constants share the list.
        failures: *ArrayList(t.Fault),
        output: T = .err,
        success_body: ?E = null,
        stack: [nesting.limit]E = undefined,
        suspension: ?@import("coroutine.zig").Frame = null,
        nested: ArrayList(*C) = .empty,
        nesting: u8 = 0,
        /// What a `[const]` bound asks for here: `maybe` in a const fn, whose own bounds are conditional too.
        const_context: ty.Constness = .not,
        castable: IdMap(ids.Def, void) = .empty,
        hidden: ArrayList(t.Opaque) = .empty,
        member_goals: ArrayList(t.MemberGoal) = .empty,
        lambda: @import("closure.zig").State = .{},
        given: ArrayList(t.Given) = .empty,
        depth: u32 = 0,
        /// Set when only the errors that leave the body are asked for.
        leaving: ?*Leaving = null,
        /// Some pattern met an error union, so a match has members to narrow.
        union_patterns: bool = false,
        /// The pattern being checked has a `ref mut` binding.
        ref_mut: bool = false,
        /// The pattern is that of a `let` without `else`, so it must match every value.
        irrefutable: bool = false,
        /// The pattern is the left side of an assignment.
        assigned: bool = false,

        pub const Refused = @import("../../types/infer.zig").Error || error{Reported};

        pub fn fault(c: *C, e: E, code: t.Code, left: T, right: T) anyerror {
            if (code == .unsatisfied_bound) {
                if (try @import("refusal.zig").of(c, e, left, right)) |own| {
                    return c.report(c.b.expr_origins[@backingInt(e)], own.code, own.left, own.right);
                }
            }
            if (code == .mismatched_types and c.exits(e)) {
                return c.add(.{
                    .origin = c.b.expr_origins[@backingInt(e)],
                    .code = code,
                    .a = try c.table.resolve(left),
                    .b = try c.table.resolve(right),
                    .exit = c.wrapped(e),
                });
            }
            return c.report(c.b.expr_origins[@backingInt(e)], code, left, right);
        }

        /// Whether `e`, which is being checked, gives the value of an exit that is wrapped in the success of `T ! E`.
        fn exits(c: *const C, e: E) bool {
            var depth = c.depth;
            if (depth != 0 and c.stack[depth - 1] == e) depth -= 1;
            var child = e;
            while (depth != 0) {
                depth -= 1;
                const parent = c.stack[depth];
                const inside = switch (c.b.exprs[@backingInt(parent)]) {
                    .call => |x| return h.wraps(c.b.exprs, x.callee),
                    .block => |x| x.tail.unwrap() == child,
                    .if_ => |x| x.then == child or x.else_.unwrap() == child,
                    .match => |x| for (c.b.list(x.arms)) |arm| {
                        if (arm.body == child) break true;
                    } else false,
                    else => false,
                };
                if (!inside) return false;
                child = parent;
            }
            return false;
        }

        /// Whether `e` calls one of the two variants of the type `T ! E`.
        fn wrapped(c: *const C, e: E) @FieldType(t.Fault, "exit") {
            const node = c.b.exprs[@backingInt(e)];
            if (node != .call) return .other;
            const callee = c.resolution[@backingInt(node.call.callee)];
            if (callee != .item) return .other;
            const def = callee.item.def;
            inline for (.{ .{ .Ok, .value }, .{ .Err, .failure } }) |pair| {
                if (c.q.lang(pair[0])) |variant| {
                    if (def == variant or c.q.parent(def) == variant) return pair[1];
                }
            }
            return .other;
        }

        /// Resolves now: the probe that fails here rolls back the variables it made.
        pub fn report(c: *C, origin: anytype, code: t.Code, left: T, right: T) Refused {
            return c.add(.{
                .origin = origin,
                .code = code,
                .a = try c.table.resolve(left),
                .b = try c.table.resolve(right),
            });
        }

        /// The types of `said` are resolved.
        pub fn add(c: *C, said: t.Fault) Refused {
            const code = said.code;
            var found = comptime_check.blamed(c, said);
            found.body = c.b.owner;
            found.output = c.output;
            found.closure = c.lambda.scope != null;
            if (c.failures.items.len != 0) {
                if (follows(c.ts, code, said.a, said.b)) return error.Reported;
                // The branches of an `if` are coerced once for their own type and once for the whole.
                for (c.failures.items) |f| {
                    if (f.code == code and std.meta.eql(f.origin, found.origin)) return error.Reported;
                }
            }
            try c.failures.append(c.a, found);
            return error.Reported;
        }

        /// Whether a fault speaks of a type that an earlier one left unknown.
        fn follows(ts: ty.Types, code: t.Code, a: T, b: T) bool {
            for ([_]T{ a, b }) |v| if (v != T.err and ts.flags(v).has_err) return true;
            return a == T.err and !code.typeless();
        }

        /// Whether to go on after `err`: the body is refused already, and more can be wrong with it.
        /// A gap that comes first still ends the body. A snapshot has to end where it began.
        pub fn tolerates(c: *const C, err: anyerror) bool {
            return c.failures.items.len != 0 and c.table.level == 0 and switch (err) {
                error.OutOfMemory, error.Canceled, error.RelowerBody => false,
                else => true,
            };
        }

        /// Reported at the expression that is being checked.
        pub fn endless(c: *C, code: t.Code, what: T) Refused {
            return c.report(
                c.b.expr_origins[@backingInt(if (c.depth != 0) c.stack[c.depth - 1] else c.b.value)],
                code,
                what,
                .err,
            );
        }

        pub fn clauses(c: *C, of: @import("../../ids.zig").Def) !T {
            return calls.clauses(c, of);
        }

        pub fn fresh(c: *C, kind: ty.InferKind) !T {
            const v = try c.table.fresh(.ty, kind);
            if (kind != .general) try c.defaults.append(c.a, v);
            return v;
        }

        pub fn adjust(c: *C, e: E, kind: t.Kind, target: T) !void {
            try c.changes.append(c.a, .{ .expr = e, .adjustment = .{ .kind = kind, .target = target } });
            c.adjust_at[@backingInt(e) + 1] += 1;
        }

        fn finish(c: *C, v: T) !T {
            const value = try types.fold.erase(c.ts, try c.table.resolve(v));
            if (value.isLocal()) return c.fault(c.b.value, .type_annotations_needed, v, .err);
            if (value == ty.Term.err or c.ts.flags(value).has_err) return error.UnwrittenBodyType;
            return value;
        }

        fn run(c: *C) !void {
            switch (c.q.kind(c.b.owner)) {
                .const_, .assoc_const, .static, .anon_const => {
                    c.const_context = .const_;
                    c.output = try @import("opaque.zig").declared(
                        c,
                        try @import("opaque.zig").output(c, try c.q.typeOf(c.b.owner), null),
                    );
                },
                .global_asm => c.output = .never,
                .fn_, .assoc_fn => {
                    c.success_body = c.b.value;
                    const s = try if (c.leaving != null)
                        @import("../../types/query.zig").outline(c.q, c.b.owner)
                    else
                        c.q.signature(c.b.owner);
                    c.const_context = if (try @import("../../types/solve/builtin.zig").constBody(c.q, c.b.owner))
                        .maybe
                    else
                        .not;
                    const args = c.ts.items(c.ts.field(try types.fold.erase(c.ts, s.sig), .sig, .tys));
                    const variadic = c.ts.field(s.sig, .sig, .flags).variadic;
                    if (args.len == 0 or args.len != c.b.params.len + @as(usize, @intFromBool(!variadic))) {
                        return error.BodySignatureArity;
                    }
                    const fixed = args.len - 1;
                    const declared = c.ts.items(c.ts.field(s.sig, .sig, .tys));
                    c.output = try @import("opaque.zig").output(c, declared[declared.len - 1].term(), s.hides());
                    // `items/wf.zig` sees the future or the walk, not what it gives.
                    if (s.hides()) |kind| {
                        const gives = if (kind == .gen) c.suspension.?.yield_ty else c.output;
                        if (c.ts.tag(gives) == .dynamic) return c.fault(c.b.value, .object_return, gives, .err);
                    }
                    for (c.b.params[0..fixed], 0..) |p, i| {
                        pattern(c, p, try @import("opaque.zig").declared(c, args[i].term()), .move) catch |err|
                            if (!c.tolerates(err)) return err;
                    }
                    if (variadic) {
                        const def = c.q.lang(.va_list) orelse return error.MissingLangItem;
                        const regions = try c.ts.list(&.{.of(.region, .re_erased)});
                        const list = try c.ts.make(.{ .adt = .{ .def = def, .args = regions } });
                        pattern(c, c.b.params[fixed], list, .move) catch |err| if (!c.tolerates(err)) return err;
                    }
                },
                else => return error.BodyOwner,
            }
            // A hint from a declared type has to show its parts.
            c.output = try calls.normalized(c, c.output);
            if (c.leaving) |l| c.output = try l.open(c, c.output);
            for (c.b.input_bounds) |bound| _ = try c.expr(bound.limit, .usize);
            if (c.b.output_limit.unwrap()) |limit| _ = try c.expr(limit, .usize);
            const before = if (c.choices) |choices| choices.widen.count() else 0;
            for (c.b.befores) |entry| c.local_ty[@backingInt(entry.local)] = try c.expr(entry.value, null);
            for (if (c.leaving == null) c.b.contracts else &.{}) |clause| {
                const e = clause.condition;
                if (clause.law) {
                    if (c.output != ty.Term.bool) return c.fault(e, .mismatched_types, c.output, .bool);
                    continue;
                }
                if (!clause.ensures) {
                    _ = try c.expr(e, .bool);
                    continue;
                }
                const node = c.b.exprs[@backingInt(e)];
                if (node != .closure or node.closure.kind != .closure) return error.GapEnsuresNonClosure;
                // A function pointer supplies the signature hint without coercing away captures.
                const arg = try c.ts.make(.{ .ref = .{ .region = .re_erased, .ty = c.output, .mutability = .not } });
                const args = try c.ts.list(&.{ .of(.ty, arg), .of(.ty, .bool) });
                const sig = try c.ts.make(.{ .sig = .{ .tys = args, .flags = .{}, .abi = .empty } });
                const hint = try c.ts.make(.{ .fn_ptr = .{ .regions = 0, .sig = sig } });
                _ = try c.hinted(e, hint);
                const actual = (try c.lambda.get(node.closure.def)).signature.sig;
                if (!try types.relate.eq(&c.table, actual, sig)) return c.fault(e, .mismatched_types, actual, sig);
            }
            _ = try c.expr(c.b.value, c.output);
            if (c.choices) |choices| if (choices.widen.count() != before) return error.RelowerBody;
            try calls.solve(c, false);
            for (c.defaults.items) |v| {
                const x = c.table.shallow(v);
                if (c.ts.get(x) == .infer) {
                    try c.table.bind(x, if (c.ts.field(x, .infer, .kind) == .int) .i32 else .prim(.f64));
                }
            }
            for (c.diverging.items) |v| {
                const x = c.table.shallow(v);
                if (c.ts.get(x) == .infer) try c.table.bind(x, .never);
            }
            try c.lateCasts();
            // What stays open may only be so because of what is wrong.
            if (c.failures.items.len != 0) return;
            try c.closeAll();
            if (c.leaving != null) {
                try calls.solve(c, false);
                return @import("ending.zig").collect(c);
            }
            for (c.b.contracts) |clause| {
                if (clause.ensures and !clause.law) {
                    const e = clause.condition;
                    const def = c.b.exprs[@backingInt(e)].closure.def;
                    const predicate = try c.lambda.get(def);
                    if (predicate.kind != .fn_) return c.fault(e, .closure_kind, .err, .err);
                    if (clause.native) continue;
                    // The contract language item requires Copy + 'static. Erased
                    // lifetimes cannot establish that a captured borrow is static.
                    for (predicate.captures) |cap| {
                        const ty_ = try c.table.resolve(cap.ty);
                        const flags = c.ts.flags(ty_);
                        if (cap.mode != .by_value or
                            flags.has_hidden or
                            flags.has_region or
                            flags.has_param or
                            flags.has_alias)
                            return error.GapEnsuresCaptureLifetime;
                        if (!try @import("closure.zig").copied(c, ty_)) return c.fault(e, .moved_capture, ty_, .err);
                    }
                }
            }
            try c.writeback();
            try @import("ending.zig").collect(c);
        }

        fn closeAll(c: *C) anyerror!void {
            try @import("closure.zig").close(c);
            for (c.nested.items) |child| {
                c.lend(child);
                defer c.reclaim(child);
                try child.closeAll();
            }
        }

        /// A function's own arguments follow from the pointer that it became.
        fn lateCasts(c: *C) anyerror!void {
            for (c.late_casts.items) |x| c.lateCast(x) catch |err| if (!c.tolerates(err)) return err;
            for (c.nested.items) |child| {
                c.lend(child);
                defer c.reclaim(child);
                try child.lateCasts();
            }
        }

        fn lateCast(c: *C, x: LateCast) anyerror!void {
            // What the defaults settled can still name both types.
            if (c.ts.tag(c.table.shallow(x.target)) == .infer or c.ts.tag(c.table.shallow(x.source)) == .infer) {
                try calls.solve(c, false);
            }
            const from = c.table.shallow(x.source);
            const to = c.table.shallow(x.target);
            const k = c.ts.get(to);
            // Nothing coerces the operand after this, so a target named later would go unchecked.
            if (k == .infer and k.infer.kind == .general) return c.fault(x.value, .type_annotations_needed, to, .err);
            // The target says nothing of the operand: `v.into() as String` does not choose the impl.
            if (c.ts.tag(from) == .infer and c.ts.get(from).infer.kind == .general) {
                return c.fault(x.value, .type_annotations_needed, from, .err);
            }
            if (coerces(k)) _ = try castInto(c, x.value, from, to) else if (k == .ptr) try c.pointee(x.cast, from, to);
        }

        /// `&x as *const _` takes the operand's pointee unless a use chose another.
        fn pointee(c: *C, e: E, source: T, target: T) !void {
            const to = c.ts.field(target, .ptr, .ty);
            const from = switch (c.ts.get(source)) {
                inline .ref, .ptr => |p| p.ty,
                else => return,
            };
            // `&[] as *const [u8]` unsizes, so the elements are of one type. Two pointees
            // that differ make another kind of cast, `&[] as *const u8` one to an element, which writeback judges.
            const x = c.ts.get(c.table.shallow(from));
            const y = c.ts.get(c.table.shallow(to));
            const element = x == .array and y != .array and y != .slice and y != .infer;
            // `&[] as *const Data` with an unsized `Data`: no array has such elements.
            if (element and !try ops.knownThin(c, to)) return c.fault(e, .invalid_cast, source, target);
            _ = if (element or y == .slice and x == .array)
                try types.relate.eq(&c.table, x.array.elem, if (y == .slice) y.slice.elem else to)
            else
                try types.relate.eq(&c.table, from, to);
        }

        /// Whether a cast to this type is always a coercion: `x.as_ref() as &str` says what `as_ref` gives.
        /// `lateCasts` coerces it, once all else is decided; the end judges only the others.
        pub fn coerces(to: ty.Kind) bool {
            return switch (to) {
                .ref, .fn_ptr, .adt, .array, .tuple, .param => true,
                .alias => |a| a.kind == .projection,
                else => false,
            };
        }

        /// Whether the target of a cast is a hint for its operand. It is for the elements of an array and for a closure
        /// (a number: `castLiteral`), not for a part behind a borrow or a call: `&[1, 2] as &[u8]` has settled on `i32`
        /// by then.
        fn tells(c: *C, value: E) bool {
            var e = value;
            while (true) switch (c.b.exprs[@backingInt(e)]) {
                .block => |x| e = x.tail.unwrap() orelse return false,
                .array, .closure => return true,
                else => return false,
            };
        }

        fn castInto(c: *C, value: E, from: T, to: T) anyerror!T {
            const mark = c.failures.items.len;
            return ops.coerce(c, value, from, to) catch |err| {
                for (c.failures.items[mark..]) |*f| {
                    if (f.code == .mismatched_types) {
                        // rustc gives an intrinsic the code of a cast that no type can have.
                        const k = c.ts.get(from);
                        f.code = if (k == .fn_def and !calls.addressed(c.q, k.fn_def.def))
                            .invalid_cast
                        else
                            .non_primitive_cast;
                    }
                }
                return err;
            };
        }

        /// An inline constant shares its parent's variables. What it owes names its own
        /// expressions, so each body keeps its own debts.
        fn lend(c: *C, child: *C) void {
            const own = child.table.owed;
            child.table = c.table;
            child.table.owed = own;
        }

        fn reclaim(c: *C, child: *C) void {
            const own = c.table.owed;
            c.table = child.table;
            c.table.owed = own;
        }

        // Inline constants have separate locals and safety scopes, but their
        // numeric variables must see constraints from later uses in the parent.
        pub fn anonymous(c: *C, d: ids.Def, expected: ?T) anyerror!T {
            if (c.nesting >= 64) return error.NestedConstDepth;
            const b = try c.a.create(h.Body);
            b.* = try @import("../lower/mod.zig").lower(c.a, c.q.bodySource(d), d, c.q.db.symbols);
            const child = try c.a.create(C);
            child.* = try initContext(c.a, c.ts, c.q, b, c.cache);
            child.failures = c.failures;
            child.nesting = c.nesting + 1;
            child.const_context = .const_;
            child.output = expected orelse try c.fresh(.general);
            c.lend(child);
            child.waits.seen = c.table.journal.items.len;
            defer c.reclaim(child);
            _ = try child.expr(b.value, child.output);
            try calls.solve(child, false);
            try c.defaults.appendSlice(c.a, child.defaults.items);
            try c.diverging.appendSlice(c.a, child.diverging.items);
            try c.nested.append(c.a, child);
            return child.output;
        }

        fn writeback(c: *C) anyerror!void {
            try calls.solve(c, true);
            for (c.nested.items) |child| {
                c.lend(child);
                defer c.reclaim(child);
                try child.writeback();
                const result = try columns(child);
                if (result.faults.len != 0) {
                    try c.failures.appendSlice(c.a, result.faults);
                    return error.Reported;
                }
                const p = c.q.column(child.b.owner, .place);
                try c.q.expectConst(child.b.owner, p.node, try child.finish(child.output));
            }
            try @import("operator.zig").decide(c);
            // Keep the origin columns cold until a variable escapes writeback.
            // Nothing is chosen any more, and many expressions have the same type.
            var finished: IdMap(T, T) = .empty;
            inline for (.{ c.expr_ty, c.pat_ty, c.local_ty, c.ty_nodes }, 0..) |col, column| {
                for (col, 0..) |*v, i| {
                    const known = if (v.isLocal()) try finished.getOrPut(c.a, v.*) else null;
                    if (known != null and known.?.found_existing) {
                        v.* = known.?.value_ptr.*;
                    } else v.* = c.finish(v.*) catch |err| {
                        // Nothing was wrong before, so this is the only one.
                        for (c.failures.items) |*failure| failure.origin = switch (column) {
                            0 => c.b.expr_origins[i],
                            1 => c.b.pat_origins[i],
                            2 => c.b.locals[i].origin,
                            3 => c.b.ty_nodes[i],
                            else => unreachable,
                        };
                        return err;
                    };
                    if (known) |k| k.value_ptr.* = v.*;
                    if (column == 0 and c.b.exprs[i] == .lit)
                        try @import("integers.zig").checkLiteral(c, @fromBackingInt(@as(u32, @intCast(i))), v.*);
                }
            }
            try @import("integers.zig").checkRanges(c);
            try @import("passing.zig").checkKeeps(c);
            for (c.aliased.items) |*x| {
                const said = try c.table.resolve(x.ty);
                if (said.isLocal()) {
                    return c.report(c.b.ty_nodes[@backingInt(x.node)], .type_annotations_needed, said, .err);
                }
                x.ty = said;
            }
            try c.sizes();
            try c.objects();
            if (comptime @hasField(@TypeOf(c.q.*), "db")) {
                try @import("../../items/wf.zig").writtenIn(c, try calls.environment(c));
            }
            for (c.changes.items) |*ch| ch.adjustment.target = try c.finish(ch.adjustment.target);
            for (c.pat_derefs) |ds| {
                for (@constCast(ds)) |*v| {
                    v.* = try c.finish(v.*);
                }
            }
            for ([_][]t.Resolution{ c.resolution, c.pat_resolution }) |col| {
                for (col) |*r| switch (r.*) {
                    .item => |*i| i.args = try c.finish(i.args),
                    .const_param => |*v| v.* = try c.finish(v.*),
                    else => {},
                };
            }
            try c.compared();
            for (c.offsets.items) |*x| x.ty = try c.finish(x.ty);
            for (c.annotations.items) |*ann| {
                ann.ty = try holes.solved(&c.table, ann.ty);
                if (ann.ty.isLocal()) return error.UnresolvedAnnotation;
                var bounded: C.Bounded = .{ .c = c, .at = switch (ann.on) {
                    .signature => continue,
                    .pat, .constructor => c.b.value,
                    inline else => |e| e,
                } };
                _ = try bounded.visit(try types.fold.erase(c.ts, ann.ty));
            }
            for (c.hidden.items) |*x| x.ty = try c.finish(x.ty);
            for (c.member_goals.items) |*g| g.pred = try c.finish(g.pred);
            try @import("opaque.zig").closed(c);
            for (c.lambda.closures.items) |*cl| {
                cl.resume_ty = try c.finish(cl.resume_ty);
                cl.return_ty = try c.finish(cl.return_ty);
                cl.yield_ty = try c.finish(cl.yield_ty);
                cl.signature.sig = try c.finish(cl.signature.sig);
                // What inference or an annotation made different is not what the bound says.
                // A variable that is solved later, or an impl's own lifetimes, bring region variables back.
                const named = try types.fold.eraseFree(c.ts, try valued(c, try c.table.resolve(cl.signature.bound)));
                var plain = c.ts.field(cl.signature.sig, .sig, .tys);
                for (@constCast(cl.task)) |*task| {
                    task.signature.sig = try c.finish(task.signature.sig);
                    task.return_ty = try c.finish(task.return_ty);
                    try c.captured(task.captures);
                    // A bound on an async closure says what the future gives.
                    const tys = try c.a.dupe(ty.Arg, c.ts.items(plain));
                    tys[tys.len - 1] = .of(.ty, task.return_ty);
                    plain = try c.ts.list(tys);
                }
                cl.signature.bound = if (try types.fold.erase(c.ts, named) == plain) named else .no_args;
                try c.captured(cl.captures);
            }
            try @import("closure.zig").finite(c);
            try ops.validate(c);
            try comptime_check.contained(c);
        }

        /// A pattern needs its constant's value while the parameters are open, so it names the item that an impl gives:
        /// `<Vec<T> as Tr>::C` can have one value for every `T`.
        fn compared(c: *C) !void {
            if (comptime !@hasField(@TypeOf(c.q.*), "db")) return;
            // The path itself owes what the choice of its impl owes.
            const mark = c.table.owed.items.len;
            defer c.table.owed.shrinkRetainingCapacity(mark);
            for (c.b.pats, c.pat_resolution) |pat, *whole| {
                const named: [2]h.Opt(h.Expr) = switch (pat) {
                    .path => |x| .{ x.value, .none },
                    .range => |x| .{ x.start, x.end },
                    else => continue,
                };
                for (named) |end| {
                    const r = &c.resolution[@backingInt(end.unwrap() orelse continue)];
                    if (r.* != .item or c.q.kind(r.item.def) != .assoc_const or !c.ts.flags(r.item.args).has_param) {
                        continue;
                    }
                    if (c.q.kind(c.q.parent(r.item.def) orelse return error.MissingAssociatedOwner) != .trait) continue;
                    var s = types.solve.Solver(Q).init(c.q, &c.table, c.cache, try calls.environment(c));
                    const from = try s.provider(r.item.def, r.item.args) orelse continue;
                    r.* = .{ .item = .{
                        .def = from.def,
                        .args = try c.finish(from.args),
                        .left = from.def == r.item.def,
                    } };
                    if (pat == .path) whole.* = r.*;
                }
            }
        }

        fn captured(c: *C, captures: []const t.Capture) !void {
            for (@constCast(captures)) |*cap| {
                cap.ty = try c.finish(cap.ty);
                for (@constCast(cap.path)) |*step| {
                    if (step.* == .field) {
                        step.field.ty = try c.finish(step.field.ty);
                    }
                }
            }
        }

        /// A bound can say `&<I as Iterator>::Item`, whose value can name the binder's lifetimes.
        fn valued(c: *C, bound: T) !T {
            if (comptime !@hasField(@TypeOf(c.q.*), "db")) return bound;
            if (!c.ts.flags(bound).has_alias) return bound;
            var s = types.solve.Solver(Q).init(c.q, &c.table, c.cache, try calls.environment(c));
            const mark = c.table.owed.items.len;
            defer c.table.owed.shrinkRetainingCapacity(mark);
            var out = bound;
            const answer = s.normalize(&out) catch |err|
                return if (err == error.EscapingAliasBinder or err == error.UnevaluatedConstant) bound else err;
            return if (answer.status == .yes) c.table.resolve(out) else bound;
        }

        /// Every object type in a body is one that it writes, or that an item with a check of its own names.
        fn objects(c: *C) !void {
            var seen: AutoHashMapUnmanaged(T, void) = .empty;
            for (c.ty_nodes, c.b.ty_nodes) |v, origin| {
                if (try @import("../../items/object.zig").refused(c.q, c.a, c.ts, v, &seen) != null) {
                    return c.report(origin, .no_object, v, .err);
                }
            }
        }

        /// A binding holds its value, so its type has a known size. So does what a closure takes, gives and keeps, and
        /// what an expression makes or overwrites.
        fn sizes(c: *C) !void {
            if (c.q.lang(.sized) == null) return;
            var proven: AutoHashMapUnmanaged(T, void) = .empty;
            const mark = c.table.owed.items.len;
            defer calls.place(c, mark, c.b.value);
            var s = types.solve.Solver(Q).init(c.q, &c.table, c.cache, try calls.environment(c));
            for (c.b.locals, c.local_ty) |local, v| {
                // `items/wf.zig` checks a function's, by `unsized_fn_params`.
                if (local.kind == .param or local.kind == .self) continue;
                try c.holds(&s, &proven, local.origin, v, .unsatisfied_bound);
            }
            const passed = try c.a.dupe(T, c.expr_ty);
            defer c.a.free(passed);
            for (c.changes.items) |ch| passed[@backingInt(ch.expr)] = ch.adjustment.target;
            for (c.b.exprs, c.expr_ty, c.b.expr_origins, 0..) |node, made, at, i| switch (node) {
                .call => try c.holds(&s, &proven, at, made, .unsized_move),
                .method => |x| {
                    try c.holds(
                        &s,
                        &proven,
                        c.b.expr_origins[@backingInt(x.receiver)],
                        passed[@backingInt(x.receiver)],
                        .unsized_move,
                    );
                    try c.holds(&s, &proven, at, made, .unsized_move);
                },
                .block => |x| for (c.b.list(x.stmts)) |stmt| switch (stmt) {
                    .expr => |y| try c.holds(
                        &s,
                        &proven,
                        c.b.expr_origins[@backingInt(y.value)],
                        passed[@backingInt(y.value)],
                        .unsized_move,
                    ),
                    .let, .item => {},
                },
                .struct_ => try c.holds(&s, &proven, at, made, .unsatisfied_bound),
                .path => if (c.unproven(i)) |f| {
                    const sig = (try c.q.signature(f.def)).sig;
                    const tys = c.ts.items(c.ts.field(sig, .sig, .tys));
                    const output = tys[tys.len - 1].term();
                    if (!try c.loose(output)) continue;
                    try c.holds(
                        &s,
                        &proven,
                        at,
                        try calls.normalized(c, try types.fold.substErase(c.ts, output, try c.table.resolve(f.args))),
                        .unsatisfied_bound,
                    );
                } else if (c.ts.tag(made) == .fn_def) {
                    const f = c.ts.get(made).fn_def;
                    if (c.q.kind(f.def) != .constructor) continue;
                    const owner = try @import("associated.zig").constructorOwner(c.q, f.def);
                    try c.holds(
                        &s,
                        &proven,
                        at,
                        try c.ts.make(.{ .adt = .{ .def = owner, .args = f.args } }),
                        .unsatisfied_bound,
                    );
                },
                .assign => |x| try c.holds(
                    &s,
                    &proven,
                    c.b.expr_origins[@backingInt(x.lhs)],
                    c.expr_ty[@backingInt(x.lhs)],
                    .unsatisfied_bound,
                ),
                .repeat => |x| try c.holds(&s, &proven, at, c.expr_ty[@backingInt(x.value)], .unsatisfied_bound),
                .closure => |x| {
                    const own = try c.lambda.get(x.def);
                    const tys = c.ts.items(c.ts.field(own.signature.sig, .sig, .tys));
                    for (x.params, tys[0..x.params.len]) |p, input| {
                        try c.holds(&s, &proven, c.b.pat_origins[@backingInt(p.pat)], input.term(), .unsatisfied_bound);
                    }
                    try c.holds(&s, &proven, at, tys[tys.len - 1].term(), .unsatisfied_bound);
                    for (own.captures) |cap| {
                        if (cap.mode == .by_value) try c.holds(&s, &proven, at, cap.ty, .unsatisfied_bound);
                    }
                },
                else => {},
            };
            // Nothing written and no value says that this type exists.
            for (c.bare_lets.items) |l| {
                var w: Held = .{ .c = c, .s = &s, .proven = &proven, .at = c.b.pat_origins[@backingInt(l.pat)] };
                _ = try w.visit(try c.table.resolve(l.ty));
            }
        }

        /// The function that this names, if it has no body: `items/wf.zig` asks for the size only where one makes the
        /// value.
        fn unproven(c: *C, i: usize) ?@FieldType(t.Resolution, "item") {
            if (comptime !@hasField(@TypeOf(c.q.*), "db")) return null;
            const f = switch (c.resolution[i]) {
                .item => |f| f,
                else => return null,
            };
            if (c.q.kind(f.def) != .assoc_fn) return null;
            const node = c.q.node(f.def);
            return if (node == .item_fn and node.item_fn.body == .none) f else null;
        }

        /// Whether a type may lack a known size, by a look at its outside.
        fn loose(c: *C, v: T) !bool {
            // The loop token is zero-sized even before its owner is instantiated.
            if (c.ts.tag(v) == .param and c.table.loops.find(v) != null) return false;
            return switch (c.ts.get(v)) {
                .prim => |p| p == .str,
                .ref, .ptr, .array, .fn_ptr, .fn_def, .closure, .coroutine, .coroutine_closure, .arbitrary_int => false,
                .tuple => |x| x.elems != T.no_args,
                .adt => |x| if (comptime @hasField(@TypeOf(c.q.*), "db")) try c.q.unsizedTail(x.def) else true,
                else => true,
            };
        }

        fn holds(c: *C, s: anytype, proven: *AutoHashMapUnmanaged(T, void), at: h.Origin, v: T, code: t.Code) !void {
            if (!try c.loose(v)) return;
            if ((try proven.getOrPut(c.a, v)).found_existing) return;
            const goal = try s.traitGoal(c.q.lang(.sized).?, try c.ts.list(&.{.of(.ty, v)}));
            const result = try s.prove(goal);
            switch (result.status) {
                .yes => {},
                .no => {
                    if (code == .unsatisfied_bound) return c.report(at, code, goal, result.failed orelse .err);
                    // `Box<dyn FnOnce()>` calls what it holds where it is.
                    if (!try c.q.enables(c.b.owner, "unsized_fn_params")) return c.report(at, code, v, .err);
                },
                .ambiguous => return error.GapBindingSize,
                .overflow => return c.report(at, .endless_goal, goal, .err),
            }
        }

        /// Each part that lies before or beside another has a known size.
        const Held = struct {
            c: *C,
            s: *types.solve.Solver(Q),
            proven: *AutoHashMapUnmanaged(T, void),
            at: h.Origin,

            pub fn visit(w: *Held, v: T) anyerror!T {
                switch (w.c.ts.get(v)) {
                    inline .array, .slice => |x| try w.c.holds(w.s, w.proven, w.at, x.elem, .unsatisfied_bound),
                    .tuple => |x| {
                        const parts = w.c.ts.items(x.elems);
                        if (parts.len != 0) {
                            for (parts[0 .. parts.len - 1]) |before| {
                                try w.c.holds(w.s, w.proven, w.at, before.term(), .unsatisfied_bound);
                            }
                        }
                    },
                    else => {},
                }
                return types.fold.mapChildren(w.c.ts, v, w);
            }
        };

        pub fn written(c: *C, id: h.TyNode, on: @FieldType(t.Typed.Annotation, "on")) !T {
            return c.noted(id, try c.lowered(id, null), on);
        }

        /// `raw` is what `id` was lowered to.
        pub fn noted(c: *C, id: h.TyNode, raw: T, on: @FieldType(t.Typed.Annotation, "on")) !T {
            const v = c.ty_nodes[@backingInt(id)];
            if (c.ts.tag(raw) != .infer) try c.annotate(raw, on);
            // `<i32 as O>::X` names no lifetime, but its value can.
            const f = c.ts.flags(raw);
            const typed = on == .pat or on == .expr and c.b.exprs[@backingInt(on.expr)] == .cast;
            if (typed and f.has_alias and !f.has_region and c.ts.flags(v).has_hidden) {
                try c.annotations.append(c.a, .{ .ty = raw, .on = on });
            }
            return v;
        }

        /// Keeps the lifetimes that the source gives, which types erase. A projection can name some that its text does
        /// not show.
        pub fn annotate(c: *C, raw: T, on: @FieldType(t.Typed.Annotation, "on")) !void {
            const flags = c.ts.flags(raw);
            var bounded: Bounded = .{ .c = c };
            // The body around a closure takes its signature to be well formed: who calls it owes the bounds.
            if (on != .signature) _ = try bounded.visit(raw);
            if (flags.has_region or
                flags.has_alias or
                bounded.found or
                flags.has_infer and try holes.repeats(&c.table, raw))
            {
                try c.annotations.append(c.a, .{ .ty = raw, .on = on });
            }
        }

        /// The types in a written one that ask how long a type parameter lasts, which no lifetime in the text shows.
        const Bounded = struct {
            c: *C,
            /// Who writes the type, once inference is done: then it owes these bounds.
            at: ?E = null,
            found: bool = false,

            pub fn visit(w: *Bounded, v: T) anyerror!T {
                const f = w.c.ts.flags(v);
                if (!f.has_param and !f.has_infer) return v;
                const k = w.c.ts.get(v);
                switch (k) {
                    .adt => |x| try w.bounds(x.def, x.args),
                    // Beside what its impl's item asks, which the value brings.
                    .alias => |x| if (x.kind == .projection) try w.bounds(x.def, x.args),
                    else => {},
                }
                return types.fold.mapChildren(w.c.ts, v, w);
            }

            fn bounds(w: *Bounded, def: @import("../../ids.zig").Def, args: T) !void {
                for (try w.c.q.predicates(def), 0..) |pred, i| {
                    if (outlives.is(w.c.ts, pred)) {
                        w.found = true;
                        if (w.at) |at| {
                            try w.c.table.owed.append(w.c.table.a, .{
                                .at = at,
                                .def = def,
                                .need = .{ .predicate = @intCast(i) },
                                .args = args,
                            });
                        }
                    }
                }
            }
        };

        pub fn lifetime(c: *C, place: @import("../../names/defs.zig").Place) !T {
            var context: @import("../../items/context.zig").Context = .{ .output = .re_erased };
            const saved = c.q.expansion;
            defer c.q.expansion = saved;
            c.q.expansion = .{ .owner = c.b.owner, .depth = c.q.stack.items.len, .buffer = place.buffer };
            const token = c.q.src(c.b.owner, place).tree.token(place.node);
            return @import("../../items/lower.zig").lifetime(
                c.q,
                c.b.owner,
                &context,
                @fromBackingInt(@backingInt(token)),
            );
        }

        /// The written type with its lifetimes. `ty_nodes` gets it without them.
        /// With `bind`, each lifetime left out is the next one of a binder around the type, not an erased one.
        pub fn lowered(c: *C, id: h.TyNode, bind: ?*u32) !T {
            const i = @backingInt(id);
            const place = c.b.ty_nodes[i].place;

            if (c.q.src(c.b.owner, place).tree.tag(place.node) == .ty_infer) {
                c.ty_nodes[i] = try c.fresh(.general);
                return c.ty_nodes[i];
            }
            var context: @import("../../items/context.zig").Context = .{ .output = .re_erased, .holes = &c.table };
            if (bind) |next| {
                context.input = true;
                context.regions = next.*;
            }
            defer if (bind) |next| {
                next.* = context.regions;
            };
            const saved = .{ c.q.expansion, c.q.types };
            defer c.q.expansion, c.q.types = saved;
            // A type with `_` in it lives in the body's interner.
            c.q.types = c.ts;
            c.q.expansion = .{ .owner = c.b.owner, .depth = c.q.stack.items.len, .buffer = place.buffer };
            const raw = try @import("../../items/lower.zig").lower(c.q, c.b.owner, &context, place.node);
            const plain = try types.fold.erase(c.ts, raw);
            c.ty_nodes[i] = try @import("opaque.zig").declared(c, plain);
            if (c.ty_nodes[i] != plain) try c.aliased.append(c.a, .{ .node = id, .ty = plain });
            return raw;
        }

        pub fn expr(c: *C, e: E, expected: ?T) anyerror!T {
            if (c.leaving) |l| if (l.takes(c, e, expected)) return l.value(c, e);
            const value = try c.hinted(e, expected);
            const to = expected orelse return c.table.shallow(value);
            if (value != to and to == c.output and try c.widenReturn(e, value, to)) return to;
            // A named slice result is a view. Borrow the place at each
            // returning expression so the normal loan check sees its source.
            if (comptime @import("../written.zig").known(Q)) {
                if (to == c.output and c.ts.tag(value) == .slice and c.ts.tag(to) == .ref and c.returned(e)) {
                    const item = c.q.node(c.b.owner);
                    if (item == .item_fn) {
                        const path_id = c.q.source(c.b.owner).tree.lengthPath(item.item_fn.ret);
                        if (path_id) |path| {
                            if (c.q.path(c.b.owner, path)) |r| {
                                if (r.res == .local) {
                                    const view = try ops.reference(c.ts, value, .not);
                                    try c.adjust(e, .{ .borrow = .{ .mutability = .not, .two_phase = false } }, view);
                                    return ops.coerceFrom(c, e, view, to, true);
                                }
                            }
                        }
                    }
                }
            }
            return ops.coerce(c, e, value, to) catch |err| if (c.tolerates(err)) .err else err;
        }

        /// Follow only tails and branch results. A local or argument can have the
        /// function's output type without being returned.
        fn returned(c: *const C, value: E) bool {
            const body = c.success_body orelse return false;
            var child = value;
            var depth = c.depth;
            while (child != body) {
                if (depth == 0) return false;
                depth -= 1;
                const parent = c.stack[depth];
                const node = c.b.exprs[@backingInt(parent)];
                if (node == .return_) return node.return_.unwrap() == child;
                if (node == .break_) {
                    // A break feeds its target, even across nested loops. Only
                    // widen if that target itself supplies the return value.
                    if (node.break_.value.unwrap() != child) return false;
                    child = node.break_.label;
                    while (depth > 0) {
                        depth -= 1;
                        if (c.stack[depth] == child) break;
                    } else return false;
                    continue;
                }
                if (node == .block) {
                    if (node.block.tail.unwrap() != child) return false;
                } else if (node == .if_) {
                    if (node.if_.then != child and node.if_.else_.unwrap() != child) return false;
                } else if (node == .match) {
                    for (c.b.list(node.match.arms)) |arm| {
                        if (arm.body == child) break;
                    } else return false;
                } else return false;
                child = parent;
            }
            return true;
        }

        fn widenReturn(c: *C, e: E, value: T, to: T) !bool {
            const choices = c.choices orelse return false;
            const origin = c.b.expr_origins[@backingInt(e)];
            if (c.b.editionAt(origin) != .blaze2027) return false;
            const dst = c.ts.get(to);
            if (dst != .adt or dst.adt.def != @import("../../items/error_set.zig").result(c.q)) return false;
            const src = c.ts.get(try c.table.resolve(value));
            if (src != .adt or src.adt.def != dst.adt.def) return false;
            const from = c.ts.items(src.adt.args);
            const into = c.ts.items(dst.adt.args);
            if (from.len != 2 or into.len != 2) return false;
            const set = c.q.lang(.error_union) orelse return false;
            if (try @import("../../types/unions.zig").injection(c.ts, set, into[1].term(), from[1].term()) == null) {
                return false;
            }
            if (!c.returned(e)) return false;
            const tr = c.q.lang(.Try) orelse return false;
            if (c.q.parent(c.q.lang(.branch) orelse return false) != tr or
                c.q.parent(c.q.lang(.from_output) orelse return false) != tr) return false;
            if (!try types.relate.eq(&c.table, from[0].term(), into[0].term())) return false;
            // The next pass checks Try and FromResidual on the expanded calls.
            return !(try choices.widen.getOrPut(c.a, origin.place)).found_existing;
        }

        pub fn hinted(c: *C, e: E, expected: ?T) anyerror!T {
            if (c.depth >= nesting.limit) return error.BodyDepth;
            c.stack[c.depth] = e;
            c.depth += 1;
            defer c.depth -= 1;
            // An unbound result is the destination of the whole join.
            // Binding it to the first arm would prevent function reification.
            const hint = switch (c.b.exprs[@backingInt(e)]) {
                .if_, .match => if (expected) |v| switch (c.ts.get(try calls.known(c, v))) {
                    .infer => |x| if (x.kind == .general) null else expected,
                    else => expected,
                } else null,
                else => expected,
            };
            c.spans[@backingInt(e)].from = c.changes.items.len;
            const loops = c.loops.items.len;
            const inferred = c.infer(e, hint) catch |err| blk: {
                if (!c.tolerates(err)) return err;
                c.loops.shrinkRetainingCapacity(loops);
                break :blk T.err;
            };
            var value = c.table.shallow(inferred);
            c.spans[@backingInt(e)].to = c.changes.items.len;
            // A declared type, such as a constant's, can name a projection.
            if (c.ts.tag(value) == .alias) value = try calls.known(c, value);
            c.expr_ty[@backingInt(e)] = value;
            // Keep the future as the call's destination. The conversion consumes
            // it before any coercion of the expression's public result.
            if (c.ts.tag(value) == .alias and c.ts.field(value, .alias, .kind) == .opaque_)
                return c.waitForCall(e, value);
            return value;
        }

        fn waitForCall(c: *C, e: E, value: T) anyerror!T {
            const i = @backingInt(e);
            const node = c.b.exprs[i];
            if (node != .call and node != .method) return value;
            if (c.b.editionAt(c.b.expr_origins[i]) != .blaze2027) return value;
            const resolution = c.resolution[i];
            if (resolution != .item) return value;
            const def = resolution.item.def;
            const kind = c.q.kind(def);
            if (kind != .fn_ and kind != .assoc_fn) return value;
            if (!(try c.q.signature(def)).is_async) return value;
            const wait = c.q.lang(.wait_future) orelse return error.MissingLangItem;
            const output = try calls.normalized(c, try @import("opaque.zig").futureOutput(c, value));
            try c.adjust(e, .{ .convert = wait }, output);
            return output;
        }

        /// What the parts of an expression coerce to. No value has an unsized type, so the parts take
        /// a type of their own and the whole coerces, as in `Box::new(f()?)` for a `Box<dyn Error>`.
        pub fn demand(c: *C, expected: ?T) !?T {
            return if (try calls.unsized(c, expected orelse return null)) null else expected;
        }

        /// A branch or a tail, which without a target still knows what is hoped for.
        pub fn part(c: *C, e: E, expected: ?T, to: ?T) anyerror!T {
            return if (to == null and expected != null) c.hinted(e, expected) else c.expr(e, expected);
        }

        fn textBound(c: *C, root: u32, goal: calls.Goal) bool {
            const pred = c.ts.get(goal.pred);
            if (pred != .is_trait or pred.is_trait.polarity != .positive) return false;
            const args = c.ts.items(pred.is_trait.args);
            if (args.len == 0 or c.table.root(args[0].term()) != root) return false;
            const d = pred.is_trait.trait;
            for (c.q.fact(d, .shell).diagnosticItems()) |item| {
                if (item.def != d) continue;
                const name = c.q.text(item.name);
                if (std.mem.eql(u8, name, "blaze_text") or std.mem.eql(u8, name, "blaze_show")) return true;
            }
            return false;
        }

        fn expectsText(c: *C, expected: T) bool {
            if (comptime !@import("../written.zig").known(Q)) return false;
            const want = c.table.shallow(expected);
            if (c.ts.tag(want) == .tuple) {
                const pair = c.ts.items(c.ts.get(want).tuple.elems);
                return pair.len == 2 and c.ts.tag(c.table.shallow(pair[1].term())) == .tuple;
            }
            if (c.ts.tag(want) != .infer) return false;
            const root = c.table.root(want) orelse return false;
            // A preceding argument may already have moved these bounds to waits.
            // Do not solve them here. The choice of argument is itself an input.
            for (c.pending.items) |goal| if (c.textBound(root, goal)) return true;
            var it = c.waits.on(root);
            while (it.next()) |goal| if (c.textBound(root, goal)) return true;
            return false;
        }

        // Only a known struct changes the meaning of a record. An open variable
        // can itself be inferred as a structural record. Never search by labels.
        fn constructor(c: *C, e: E, expected: ?T) !void {
            const choices = c.choices orelse return;
            const origin = c.b.expr_origins[@backingInt(e)];
            if (c.b.editionAt(origin) != .blaze2027) return;
            const target = c.ts.get(try calls.known(c, expected orelse return));
            if (target != .adt or c.q.kind(target.adt.def) != .struct_) return;
            if (!(try choices.constructors.getOrPut(c.a, origin.place)).found_existing) return error.RelowerBody;
        }

        fn infer(checker: *C, expression: E, expected: ?T) anyerror!T {
            if (checker.choices) |choices| {
                if (expected) |want| {
                    if (choices.pending.get(expression)) |site| {
                        if (checker.expectsText(want)) {
                            try choices.borrowed.put(checker.a, site.literal, site.operands);
                            return error.RelowerBody;
                        }
                    }
                }
            }
            const expr_index = @backingInt(expression);
            switch (checker.b.exprs[expr_index]) {
                .yield_ => |x| return @import("coroutine.zig").yieldValue(checker, expression, x),
                .suspend_ => return .unit,
                .closure => |x| return @import("closure.zig").infer(checker, expression, x, expected),
                .local => |l| {
                    if (checker.lambda.scope) |closure| try closure.use(checker, l, expression);
                    checker.resolution[expr_index] = .{ .local = l };
                    const inferred = checker.local_ty[@backingInt(l)];
                    if (inferred == ty.Term.err and checker.failures.items.len == 0) return error.LocalBeforeBinding;
                    return inferred;
                },
                .tuple => |x| {
                    if (x.labels != .empty or x.len == 0) try checker.constructor(expression, expected);
                    return ops.infer(checker, expression, expected);
                },
                .struct_ => |x| return record(checker, expression, x, expected),
                .path => |p| {
                    if (p.parameter_default) {
                        const target = checker.resolution[
                            @backingInt(checker.argument_of orelse
                                return error.MissingDefinition)
                        ];
                        if (target != .item) return T.err;
                        const definition = p.base.res.def;
                        _ = checker.q.bodySource(definition);
                        const owner = checker.q.parent(definition) orelse return error.MissingDefinition;
                        const args = if (checker.q.kind(owner) == .type_alias) T.no_args else target.item.args;
                        return @import("associated.zig").resolved(checker, expression, definition, args);
                    }
                    if (h.reflection(checker.b.exprs[expr_index])) |r| {
                        return comptime_check.domainType(checker, expression, r);
                    }
                    return if (p.base == .expected)
                        omitted.value(checker, expression, p.rest, expected)
                    else
                        calls.path(checker, expression, p);
                },
                .call => |x| return calls.call(checker, expression, x, expected),
                .method => |x| return calls.method(checker, expression, x, expected),
                .cast => |x| {
                    const target = try checker.written(x.ty, .{ .expr = expression });
                    const source = try checker.hinted(x.value, if (checker.tells(x.value)) target else null);
                    if (source == T.err) return target;
                    const right = checker.ts.get(checker.table.shallow(target));
                    try ops.castLiteral(checker, x.value, source, target);
                    const left = checker.ts.get(checker.table.shallow(source));
                    const open = right == .ptr and (target.isLocal() or source.isLocal());
                    if (open or left == .infer or right == .infer or coerces(right)) {
                        try checker.late_casts.append(checker.a, .{
                            .cast = expression,
                            .value = x.value,
                            .source = source,
                            .target = target,
                        });
                    }
                    return target;
                },
                .block => |x| {
                    const sized = try checker.demand(expected);
                    if (x.record_update and x.stmts.len == 0) {
                        try checker.constructor(expression, sized);
                        const want = sized orelse
                            return checker.fault(expression, .type_annotations_needed, .err, .err);
                        const shape = checker.ts.get(try calls.known(checker, want));
                        if (shape != .tuple or shape.tuple.names == .empty) {
                            return checker.fault(expression, .type_annotations_needed, want, .err);
                        }
                        const choices = checker.choices orelse return error.ExpressionSyntax;
                        const slot = try choices.update_fields.getOrPut(
                            checker.a,
                            checker.b.expr_origins[expr_index].place,
                        );
                        if (slot.found_existing) return error.ExpressionSyntax;
                        slot.value_ptr.* = shape.tuple.names;
                        return error.RelowerBody;
                    }
                    const target = if (x.labelled) sized orelse try checker.fresh(.general) else sized;
                    if (x.labelled) try checker.loops.append(checker.a, .{ .label = expression, .ty = target.? });
                    defer if (x.labelled) {
                        _ = checker.loops.pop();
                    };
                    var diverges = false;
                    for (checker.b.list(x.stmts), 0..) |stmt, pos| switch (stmt) {
                        .let => |l| {
                            if (l.limit.unwrap()) |limit| _ = try checker.expr(limit, .usize);
                            const hint = if (l.ty.unwrap()) |id|
                                try checker.written(id, .{ .pat = l.pat })
                            else if (x.record_update and pos + 1 == x.stmts.len)
                                sized
                            else
                                null;
                            var value = if (l.init.unwrap()) |init|
                                try checker.expr(init, hint)
                            else
                                hint orelse try checker.fresh(.general);
                            // What the source says of `x` in `let x: u8 = true;` still holds.
                            if (value == T.err) value = hint orelse value;
                            // `let m = panic!(); f(&m)`: what is never made has the type that its uses want.
                            if (hint == null and value == ty.Term.never) {
                                value = try ops.coerce(checker, l.init.unwrap().?, value, try checker.fresh(.general));
                            }
                            if (l.init.unwrap()) |init| diverges = diverges or ends(checker, init);
                            if (l.else_.unwrap()) |alt| _ = try checker.expr(alt, .never);
                            checker.irrefutable = l.else_ == .none;
                            defer checker.irrefutable = false;
                            checker.assigned = l.assigned;
                            defer checker.assigned = false;
                            (if (l.init.unwrap()) |init|
                                scrutinee(checker, l.pat, init, value, l.look)
                            else
                                pattern(checker, l.pat, value, .move)) catch |err|
                                if (!checker.tolerates(err)) return err;
                            if (l.init == .none and hint == null) {
                                try checker.bare_lets.append(checker.a, .{ .pat = l.pat, .ty = value });
                            }
                            if (checker.lambda.scope) |closure| {
                                if (l.init.unwrap()) |init| {
                                    try closure.patterns.put(checker.a, init, try checker.a.dupe(h.Pat, &.{l.pat}));
                                }
                            }
                        },
                        .expr => |s| {
                            _ = try checker.expr(s.value, if (s.semi) null else .unit);
                            diverges = diverges or ends(checker, s.value);
                        },
                        .item => |definition| try checker.q.answer(definition),
                    };
                    if (x.tail.unwrap()) |tail| {
                        return if (x.labelled) checker.expr(tail, target) else checker.part(tail, expected, target);
                    }
                    if (x.labelled) {
                        if (!diverges) try checker.exitValue(expression, .none, target.?);
                        if (checker.loops.items[checker.loops.items.len - 1].used or !diverges) return target.?;
                    }
                    if (diverges) return .never;
                    if (checker.success_body) |body| {
                        // Deferred parameter bindings wrap the body in a block with the same source.
                        if (std.meta.eql(
                            checker.b.expr_origins[@backingInt(body)].place,
                            checker.b.expr_origins[expr_index].place,
                        ) and
                            try checker.implicitSuccess(expression))
                        {
                            return checker.output;
                        }
                    }
                    return .unit;
                },
                .if_ => |x| {
                    _ = try checker.expr(x.cond, .bool);
                    if (x.else_.unwrap()) |other| {
                        if (try checker.demand(expected)) |target| {
                            _ = try checker.expr(x.then, target);
                            _ = try checker.expr(other, target);
                            return target;
                        }
                        const first = try checker.part(x.then, expected, null);
                        const second = try checker.part(other, expected, null);
                        var both: Join = .{ .ty = first };
                        try both.add(checker, other, second);
                        _ = try ops.coerce(checker, x.then, first, both.ty);
                        _ = try ops.coerce(checker, other, second, both.ty);
                        return both.ty;
                    }
                    // Only `()` can come of the side that is not written.
                    if (try checker.demand(expected)) |target| {
                        const known = checker.table.shallow(target);
                        if (known != ty.Term.unit and known != ty.Term.never and checker.ts.tag(known) != .infer) {
                            _ = try checker.expr(x.then, known);
                            return checker.fault(expression, .missing_else, .unit, known);
                        }
                    }
                    _ = try checker.expr(x.then, .unit);
                    return .unit;
                },
                .let_ => |x| {
                    scrutinee(checker, x.pat, x.value, try checker.expr(x.value, null), x.look) catch |err|
                        if (!checker.tolerates(err)) return err;
                    if (checker.lambda.scope) |closure| {
                        try closure.patterns.put(checker.a, x.value, try checker.a.dupe(h.Pat, &.{x.pat}));
                    }
                    return .bool;
                },
                .match => |x| {
                    const inferred = try checker.expr(x.value, null);
                    var joined: Join = .{};
                    // Arms that agree with each other are one error where `()` is wanted, not one each.
                    const wanted = try checker.demand(expected);
                    const target = if (wanted != null and checker.table.shallow(wanted.?) == T.unit) null else wanted;
                    const arms = checker.b.list(x.arms);
                    var covered: @import("../unions.zig").Covered = .{};
                    // `match s.as_ref() { b if b.len() == 1 => .., "k" => .. }`: a later pattern says what `b` is.
                    for (arms) |arm| {
                        scrutinee(checker, arm.pat, x.value, inferred, x.look) catch |err|
                            if (!checker.tolerates(err)) return err;
                        if (checker.union_patterns) try covered.arm(checker, arm);
                    }
                    for (arms) |arm| {
                        if (arm.guard.unwrap()) |guard| _ = try checker.expr(guard, .bool);
                        const value = try checker.part(arm.body, expected, target);
                        if (target == null) {
                            joined.add(checker, arm.body, value) catch |err| if (!checker.tolerates(err)) return err;
                        }
                    }
                    if (checker.lambda.scope) |closure| {
                        const pats = try checker.a.alloc(h.Pat, arms.len);
                        for (pats, arms) |*to, arm| to.* = arm.pat;
                        try closure.patterns.put(checker.a, x.value, pats);
                    }
                    if (target == null) {
                        for (arms) |arm| {
                            _ = ops.coerce(
                                checker,
                                arm.body,
                                checker.expr_ty[@backingInt(arm.body)],
                                joined.ty,
                            ) catch |err|
                                if (!checker.tolerates(err)) return err;
                        }
                    }
                    return if (arms.len == 0) .never else target orelse joined.ty;
                },
                .loop => |x| {
                    try checker.loops.append(checker.a, .{
                        .label = expression,
                        .ty = try checker.demand(expected) orelse try checker.fresh(.general),
                    });
                    _ = try checker.expr(x.body, .unit);
                    const frame = checker.loops.pop().?;
                    return if (frame.used) frame.ty else .never;
                },
                .break_ => |x| {
                    var j = checker.loops.items.len;
                    while (j > 0) {
                        j -= 1;
                        if (checker.loops.items[j].label != x.label) continue;
                        checker.loops.items[j].used = true;
                        try checker.exitValue(expression, x.value, checker.loops.items[j].ty);
                        return .never;
                    }
                    return error.UnknownLoop;
                },
                .inline_for => |x| return comptime_check.loop(checker, expression, x),
                .continue_ => return .never,
                .return_ => |x| {
                    if (!checker.inFunction()) return checker.fault(expression, .return_outside_function, .err, .err);
                    if (x == .none and try checker.implicitSuccess(expression)) return .never;
                    if (x == .none and !try types.relate.eq(&checker.table, checker.output, .unit)) {
                        return checker.fault(expression, .missing_return_value, .unit, checker.output);
                    }
                    try checker.exitValue(expression, x, checker.output);
                    return .never;
                },
                else => return ops.infer(checker, expression, expected),
            }
        }

        /// Whether the innermost body around an expression is a function's or a closure's.
        pub fn inFunction(c: *const C) bool {
            if (c.lambda.scope != null) return true;
            const k = c.q.kind(c.b.owner);
            return c.nesting == 0 and (k == .fn_ or k == .assoc_fn);
        }

        /// Whether nothing runs after `e`. An `if` whose both sides return has the type that was asked of it.
        fn ends(c: *C, e: E) bool {
            if (c.expr_ty[@backingInt(e)] == ty.Term.never) return true;
            return switch (c.b.exprs[@backingInt(e)]) {
                .if_ => |x| if (x.else_.unwrap()) |other| c.ends(x.then) and c.ends(other) else false,
                .match => |x| for (c.b.list(x.arms)) |arm| {
                    if (!c.ends(arm.body)) break false;
                } else true,
                .block => |x| if (x.labelled) false else if (x.tail.unwrap()) |tail| c.ends(tail) else false,
                else => false,
            };
        }

        fn implicitSuccess(c: *C, e: E) !bool {
            const i = @backingInt(e);
            if (c.success_body == null or
                !@import("../../edition.zig").enabled(.modes, c.b.editionAt(c.b.expr_origins[i])))
            {
                return false;
            }
            // Lowering has wrapped every exit of `T ! E`, the omitted ones too.
            const body = c.b.exprs[@backingInt(c.success_body.?)];
            if (body == .call and h.wraps(c.b.exprs, body.call.callee)) return false;
            // An omitted exit contributes no errors. Check Try and its output
            // in the body pass once the error set is known.
            if (c.leaving) |l| if (c.output == l.output) return true;
            const output = try c.table.resolve(c.output);
            if (output == ty.Term.unit) return false;
            const flags = c.ts.flags(output);
            if (flags.has_param or flags.has_infer or flags.has_placeholder or flags.has_err) return false;
            const tr = c.q.lang(.Try) orelse return false;
            const from = c.q.lang(.from_output) orelse return false;
            if (c.q.parent(from) != tr) return false;
            const args = try c.ts.list(&.{.of(.ty, output)});
            var s = types.solve.Solver(Q).init(c.q, &c.table, c.cache, try calls.environment(c));
            const mark = c.table.owed.items.len;
            defer calls.place(c, mark, e);
            const goal = try s.traitGoal(tr, args);
            switch ((try s.prove(goal)).status) {
                .yes => {},
                .no, .ambiguous => return false,
                .overflow => return c.endless(.endless_goal, goal),
            }
            // Try::from_output takes Self::Output. Normalize it without inferring a return type.
            const sig = try calls.signature(c, from, args);
            const terms = c.ts.items(c.ts.field(sig, .sig, .tys));
            if (terms.len != 2 or
                terms[1].term() != output or
                try calls.normalized(c, terms[0].term()) != ty.Term.unit)
            {
                return false;
            }
            try calls.demands(c, e, tr, args, true);
            try calls.demands(c, e, from, args, true);
            c.resolution[i] = .{ .item = .{ .def = from, .args = args } };
            return true;
        }

        fn exitValue(c: *C, e: E, v: h.Opt(E), to: T) !void {
            if (v.unwrap()) |value| {
                _ = try c.expr(value, to);
            } else if (!try types.relate.eq(&c.table, to, .unit)) {
                return c.fault(e, .mismatched_types, .unit, to);
            }
        }
    };
}

const LateCast = struct { cast: E, value: E, source: T, target: T };
const FieldKey = struct { owner: ids.Def, name: ids.Symbol };
const FieldMap = IdMap(FieldKey, u32);

pub fn fields(c: anytype, d: ids.Def) ![]const ids.Def {
    const adt = try c.q.adt(d);
    // Only a match names a variant's field.
    if (adt.kind == .enum_) return &.{};
    return indexFields(c, d, adt.variants[0].fields);
}

pub fn indexFields(c: anytype, d: ids.Def, fs: []const ids.Def) ![]const ids.Def {
    if (!(try c.indexed.getOrPut(c.a, d)).found_existing) {
        for (fs, 0..) |f, i| {
            if (c.q.name(f) == .empty) continue;
            const key: FieldKey = .{ .owner = d, .name = c.q.name(f) };
            if (c.field_index.contains(key)) return error.DuplicateFieldDefinition;
            try c.field_index.put(c.a, key, @intCast(i));
        }
    }
    return fs;
}

pub fn fieldIndex(c: anytype, d: ids.Def, fs: []const ids.Def, name: ids.Symbol) !?u32 {
    if (fs.len == 0 or c.q.name(fs[0]) != .empty) return c.field_index.get(.{ .owner = d, .name = name });
    return numbered(c.q.text(name), fs.len);
}

/// The field of a tuple struct that a record literal or pattern calls `word`.
pub fn numbered(word: []const u8, count: usize) ?u32 {
    if (word.len == 0 or (word.len > 1 and word[0] == '0')) return null;
    for (word) |ch| if (!std.ascii.isDigit(ch)) return null;
    const i = std.fmt.parseUnsigned(u32, word, 10) catch return null;
    return if (i < count) i else null;
}

pub fn fieldType(c: anytype, d: ids.Def, args: T) !T {
    const value = try types.fold.substErase(c.ts, try c.q.typeOf(d), args);
    if (c.ts.flags(value).has_alias) return calls.deferProjections(c, c.b.value, value);
    return value;
}

/// The field `name` of the struct or union `v`, if it has one.
pub fn project(c: anytype, e: E, v: T, name: ids.Symbol) !?union(enum) { value: T, private } {
    if (comptime !@hasDecl(@TypeOf(c.q.*), "name")) return error.RecordField;
    const adt = c.ts.get(v).adt;
    const fs = try fields(c, adt.def);
    const i = try fieldIndex(c, adt.def, fs, name) orelse return null;
    if (comptime @hasDecl(@TypeOf(c.q.*), "row") or @hasDecl(@TypeOf(c.q.*), "visible")) {
        if (!try @import("../visibility.zig").visible(c.q, fs[i], c.b.owner)) return .private;
    }
    c.resolution[@backingInt(e)] = .{ .field = i };
    return .{ .value = try fieldType(c, fs[i], adt.args) };
}

const omitted = @import("expected.zig");

fn fieldFault(
    c: anytype,
    e: E,
    code: t.Code,
    result: T,
    owner: ids.Def,
    name: ids.Symbol,
    replacement: ids.Symbol,
) anyerror {
    return c.add(.{
        .origin = c.b.expr_origins[@backingInt(e)],
        .code = code,
        .a = try c.table.resolve(result),
        .record_owner = c.q.name(owner),
        .name = name,
        .member = true,
        .replacement = replacement,
    });
}

fn correction(c: anytype, fs: []const ids.Def, given: []const h.FieldInit, name: ids.Symbol) !ids.Symbol {
    if (comptime !@hasDecl(@TypeOf(c.q.*), "row") and !@hasDecl(@TypeOf(c.q.*), "visible")) return .empty;
    var candidate: ids.Symbol = .empty;
    for (fs) |field| {
        const other = c.q.name(field);
        if (other == .empty or !@import("../stored.zig").nearName(c.q.text(name), c.q.text(other))) continue;
        if (!try @import("../visibility.zig").visible(c.q, field, c.b.owner)) continue;
        for (given) |f| {
            if (f.name == other) break;
        } else {
            if (candidate != .empty) return .empty;
            candidate = other;
        }
    }
    return candidate;
}

fn fieldValue(c: anytype, e: E, want: T, owner: ids.Def, name: ids.Symbol) anyerror!void {
    const mark = c.failures.items.len;
    defer for (c.failures.items[mark..]) |*f| {
        if (f.code != .mismatched_types or f.member) continue;
        if (!std.meta.eql(f.origin, c.b.expr_origins[@backingInt(e)])) continue;
        f.record_owner = c.q.name(owner);
        f.name = name;
        f.member = true;
    };
    _ = try c.expr(e, want);
}

fn record(c: anytype, e: E, x: @FieldType(h.Node, "struct_"), expected: ?T) anyerror!T {
    if (comptime !@hasDecl(@TypeOf(c.q.*), "name")) return error.RecordFacts;
    const path = x.path;
    if (path.rest.len > 1 or path.args.len > 1) return error.RecordPath;
    const associated = @import("associated.zig");
    var fixed: ?T = null;
    if (try associated.record(c, e, path)) |found| {
        try associated.given(c, e, found.raw);
        fixed = found.ty;
    }
    const rest: []const ids.Symbol = if (fixed == null) path.rest else &.{};
    const target = if (fixed) |v| c.ts.field(v, .adt, .def) else switch (path.base) {
        .res => |r| switch (r) {
            .def => |item| item,
            .self_type, .self_constructor => |impl| blk: {
                if (c.q.kind(impl) != .impl) return error.AbstractSelfRecord;
                fixed = try associated.selfType(c, impl);
                if (c.ts.tag(fixed.?) != .adt) return error.NonAdtSelfRecord;
                try associated.given(c, e, try c.q.typeOf(impl));
                break :blk c.ts.field(fixed.?, .adt, .def);
            },
            else => return error.RecordResolution,
        },
        .lang => |item| try @import("../../types/query.zig").named(c.q, item),
        .expected => blk: {
            fixed = try omitted.adt(c, c.b.expr_origins[@backingInt(e)], rest, expected);
            break :blk c.ts.field(fixed.?, .adt, .def);
        },
        else => return error.RecordQualification,
    };
    var d = if (c.q.kind(target) == .variant) c.q.parent(target) orelse return error.VariantParent else target;
    if (c.q.kind(d) == .type_alias) {
        const subst = try calls.freshArgs(c, d);
        const raw = if (path.args.len != 0) try associated.explicit(c, e, d, subst, &path.args[0]) else subst;
        try associated.given(c, e, try types.fold.subst(c.ts, try c.q.typeOf(d), raw));
        // `type A<T> = <T as Tr>::B;` names a struct once the impl of `Tr` is known.
        fixed = try c.table.resolve(try calls.known(c, try fieldType(c, d, subst)));
        if (c.ts.tag(fixed.?) != .adt) return error.RecordAlias;
        d = c.ts.field(fixed.?, .adt, .def);
    }
    switch (c.q.kind(d)) {
        .struct_, .enum_, .union_ => {},
        else => return error.RecordKind,
    }
    const adt = try c.q.adt(d);
    if (adt.kind != .enum_ and adt.flags.non_exhaustive and d.crate != c.b.owner.crate) {
        return error.NonExhaustiveConstruction;
    }
    const args = if (fixed) |v| c.ts.field(v, .adt, .args) else try calls.freshArgs(c, d);
    if (path.args.len != 0 and fixed == null) {
        try c.annotate(try associated.explicit(c, e, d, args, &path.args[0]), .{ .args = e });
    }
    const result = try c.ts.make(.{ .adt = .{ .def = d, .args = args } });
    // A bare variable expects nothing. Tied to it now, `0..3` would meet its `?X: Iterator` before the fields
    // are seen, and a bound in scope such as `Range<T>: Iterator` would choose T.
    if (expected) |hint| {
        if (c.ts.tag(c.table.shallow(hint)) != .infer and !try calls.unsized(c, hint)) {
            _ = try types.relate.eq(&c.table, result, hint);
        }
    }
    try calls.bounds(c, e, d, args);
    const variant = if (adt.kind == .enum_) blk: {
        const name = if (rest.len == 1)
            rest[0]
        else if (c.q.kind(target) == .variant)
            c.q.name(target)
        else
            return error.RecordVariant;
        if (!(try c.indexed.getOrPut(c.a, d)).found_existing) {
            for (adt.variants, 0..) |v, j| {
                try c.field_index.put(c.a, .{ .owner = d, .name = c.q.name(v.def) }, @intCast(j));
            }
        }
        break :blk adt.variants[c.field_index.get(.{ .owner = d, .name = name }) orelse return error.RecordVariant];
    } else if (rest.len == 0) adt.variants[0] else return error.RecordAssociated;
    c.resolution[@backingInt(e)] = .{ .item = .{ .def = variant.def, .args = args } };
    const fs = try indexFields(c, variant.def, variant.fields);
    if (adt.kind != .struct_ and x.base != .none) return error.NonStructUpdate;
    if (adt.kind == .union_ and x.fields.len != 1) return error.UnionFieldCount;
    const seen = try fill(c.a, bool, fs.len, false);
    for (c.b.list(x.fields), x.fields.start..) |f, label| {
        const index = try fieldIndex(c, variant.def, fs, f.name) orelse
            return fieldFault(
                c,
                e,
                .not_a_struct_field,
                result,
                d,
                f.name,
                try correction(c, fs, c.b.list(x.fields), f.name),
            );
        if (seen[index]) return fieldFault(c, e, .duplicate_field, result, d, f.name, .empty);
        seen[index] = true;
        try fieldValue(c, f.value, try fieldType(c, fs[index], args), d, f.name);
        c.label_indices[label] = index;
    }
    switch (x.base) {
        .none, .rest => {
            if (x.base == .rest and adt.kind != .struct_) return error.VariantDefaultFields;
            if (adt.kind != .union_ and x.fields.len != fs.len) {
                for (fs, seen) |f, explicit| {
                    if (explicit or (x.base == .rest and try omitted.default(c.q, f) != null)) continue;
                    return fieldFault(c, e, .missing_field, result, d, c.q.name(f), .empty);
                }
            }
        },
        .value => |base| if (!try c.q.enables(c.b.owner, "type_changing_struct_update")) {
            _ = try c.expr(base, result);
        } else {
            var original = try calls.known(c, try c.hinted(base, result));
            // `..Default::default()` says nothing about its own type.
            // `..BitPtr::DANGLING` has parameters that only the result decides.
            if ((try c.table.holds(original)).has_infer and try types.relate.eq(&c.table, original, result)) {
                original = c.table.shallow(result);
            }
            const k = c.ts.get(original);
            if (k != .adt or k.adt.def != d) return c.fault(base, .mismatched_types, original, result);
            for (fs, seen) |f, explicit| {
                if (explicit) continue;
                const a = try fieldType(c, f, k.adt.args);
                const b = try fieldType(c, f, args);
                if (!try types.relate.eq(&c.table, a, b)) return c.fault(base, .mismatched_types, a, b);
            }
        },
    }
    return result;
}
